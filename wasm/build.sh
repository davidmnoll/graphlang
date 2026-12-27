#!/bin/bash
# Builds the evaluator (formal/GraphlangWasm.lean) as WebAssembly.
#
# Lean publishes no WebAssembly build of its runtime or core library for this version, so this
# compiles both here: libuv (with Lean's own patch), Lean's runtime, the C of every core module the
# evaluator imports, and the evaluator itself. Needs Emscripten (emcc), git, curl and the Lean
# toolchain. Everything lands in wasm/build, which is not kept in git; the result is copied to
# wasm/dist.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$HERE")
B=$HERE/build
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN)}
PY=${PYTHON:-/usr/bin/python3}
cd "$ROOT/formal"
LEAN=$(lake env which lean)
VERSION=$(lean --version | sed -E 's/.*version ([0-9.]+).*/\1/')
LEANSRC=$B/lean4-$VERSION/src
FLAGS="-O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -DNDEBUG -DLEAN_EMSCRIPTEN"
mkdir -p "$B"

echo "== sources (Lean $VERSION)"
if [ ! -d "$LEANSRC/util" ]; then
  [ -f "$B/lean4-src.tar.gz" ] || curl -fsSL -o "$B/lean4-src.tar.gz" \
    "https://github.com/leanprover/lean4/archive/refs/tags/v$VERSION.tar.gz"
  (cd "$B" && tar xzf lean4-src.tar.gz "lean4-$VERSION/src")
fi
UV=$B/libuv-src/libuv
if [ ! -d "$UV" ]; then
  mkdir -p "$B/libuv-src"
  git clone -q --depth 1 --branch v1.48.0 https://github.com/libuv/libuv "$UV"
fi

echo "== the evaluator, natively (this also writes its C)"
if [ "${1:-}" != --built ]; then lake build Graphlang >/dev/null; fi

echo "== C for every module the evaluator imports"
mkdir -p "$B/c"
$PY "$ROOT/formal/closure.py" "$LEANSRC" "$ROOT/formal" -- GraphlangWasm > "$B/closure.txt"
emit() {
  mod=$1; path=$2; out=$B/c/$mod.c
  [ -s "$out" ] && return 0
  case "$path" in
    "$LEANSRC"/*) (cd "$LEANSRC" && "$LEAN" -c "$out.tmp" "${path#$LEANSRC/}" >/dev/null) && mv "$out.tmp" "$out" ;;
    "$ROOT"/formal/*) cp "$ROOT/formal/.lake/build/ir/${mod//.//}.c" "$out" ;;
    *) echo "unexpected source: $path" >&2; return 1 ;;
  esac
}
export -f emit; export B LEANSRC LEAN ROOT
# our own modules are always refreshed
grep -v "$LEANSRC" "$B/closure.txt" | while read -r m p; do rm -f "$B/c/$m.c"; done
xargs -P "$JOBS" -L 1 bash -c 'emit "$0" "$1"' < "$B/closure.txt"

# Init imports IO.rand even in a pure library. Seed only that unused generator
# deterministically, leaving IO.getRandomBytes unavailable in this reactor.
mkdir -p "$B/patched/Init/Data"
sed 's/let seed := UInt64.toNat (ByteArray.toUInt64LE! (← IO.getRandomBytes 8))/let seed := 0/' \
  "$LEANSRC/Init/Data/Random.lean" > "$B/patched/Init/Data/Random.lean"
(cd "$B/patched" && "$LEAN" -c "$B/c/Init.Data.Random.c" Init/Data/Random.lean)

echo "== headers"
mkdir -p "$B/gen/lean"
cp "$(lean --print-prefix)/include/lean/version.h" "$B/gen/lean/version.h"
printf '#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n' > "$B/gen/lean/config.h"
printf '#define LEAN_GITHASH "%s"\n' "$(lean --version | sed -E 's/.*commit ([0-9a-f]+).*/\1/')" > "$B/gen/githash.h"
INC="-I$B/gen -I$LEANSRC/include -I$LEANSRC -I$UV/include"

cc() { # source, object, compiler, extra flags
  [ "$2" -nt "$1" ] && return 0
  $3 $FLAGS $INC $4 -c "$1" -o "$2"
}
export -f cc; export FLAGS INC

echo "== libuv"
mkdir -p "$B/obj/uv"
UVSRC="fs-poll idna inet random strscpy strtok thread-common threadpool timer uv-common
  uv-data-getter-setters version unix/async unix/core unix/dl unix/fs unix/getaddrinfo
  unix/getnameinfo unix/loop-watcher unix/loop unix/pipe unix/poll unix/process
  unix/random-devurandom unix/signal unix/stream unix/tcp unix/thread unix/tty unix/udp
  unix/no-proctitle"
for f in $UVSRC; do echo "$UV/src/$f.c $B/obj/uv/${f//\//_}.o"; done |
  xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" emcc "-I'"$UV"'/src -D_FILE_OFFSET_BITS=64 -D_LARGEFILE_SOURCE -D_GNU_SOURCE -w"'

echo "== Lean's runtime"
# Match the C signatures emitted by this Lean toolchain.
mkdir -p "$B/patched/runtime/uv"
sed 's/lean_uv_os_get_group() {/lean_uv_os_get_group(uint64_t) {/' \
  "$LEANSRC/runtime/uv/system.cpp" > "$B/patched/runtime/uv/system.cpp"
sed -E 's/(lean_io_create_temp(file|dir))\(lean_object \* \/\* w \*\/\)/\1()/' \
  "$LEANSRC/runtime/io.cpp" > "$B/patched/runtime/io.cpp"
mkdir -p "$B/obj/rt"
RT="debug thread mpz utf8 object apply exception interrupt memory stackinfo compact init_module io
  hash byteslice platform alloc allocprof sharecommon stack_overflow process object_ref mpn mutex
  libuv uv/net_addr uv/event_loop uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal openssl cadical"
for f in $RT; do
  src=$LEANSRC/runtime/$f.cpp; [ -f "$B/patched/runtime/$f.cpp" ] && src=$B/patched/runtime/$f.cpp
  echo "$src $B/obj/rt/${f//\//_}.o"
done | xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" em++ "-std=c++20 -w -include mutex"'

echo "== the modules"
mkdir -p "$B/obj/lean"
while read -r m p; do echo "$B/c/$m.c $B/obj/lean/$m.o"; done < "$B/closure.txt" |
  xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" emcc "-w"'

echo "== link"
mkdir -p "$HERE/dist"
emcc $FLAGS $INC -c "$ROOT/formal/shim.c" -o "$B/obj/shim.o"
# Stale objects from a previous import graph must never reach the linker.
objects=()
while read -r m p; do objects+=("$B/obj/lean/$m.o"); done < "$B/closure.txt"
em++ $FLAGS "$B/obj/shim.o" "${objects[@]}" "$B"/obj/rt/*.o "$B"/obj/uv/*.o \
  --no-entry -o "$B/graphlang.wasm" \
  -s ALLOW_MEMORY_GROWTH=1 -s STACK_SIZE=8MB -s FILESYSTEM=0 \
  -s EXPORTED_FUNCTIONS=_graphlang_start,_graphlang_call,_malloc,_free
$PY "$ROOT/formal/closure.py" --index-wasm "$ROOT/formal/.lake/stdlib.rows" "$B/graphlang.wasm"
mv "$B/graphlang.wasm" "$HERE/dist/graphlang.wasm"
cp "$HERE/graphlang-wasm.mjs" "$HERE/dist/"
ls -l "$HERE/dist/graphlang.wasm"
