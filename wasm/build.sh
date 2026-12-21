#!/bin/bash
# Builds the evaluator (server/GraphlangWasm.lean) as WebAssembly.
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
cd "$ROOT/server"
LEAN=$(lake env which lean)
VERSION=$(lean --version | sed -E 's/.*version ([0-9.]+).*/\1/')
LEANSRC=$B/lean4-$VERSION/src
FLAGS="-O2 -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN"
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
lake build GraphlangWasm >/dev/null

echo "== C for every module the evaluator imports"
mkdir -p "$B/c"
$PY "$HERE/closure.py" "$LEANSRC" "$ROOT/formal" "$ROOT/server" -- GraphlangWasm > "$B/closure.txt"
emit() {
  mod=$1; path=$2; out=$B/c/$mod.c
  [ -s "$out" ] && return 0
  case "$path" in
    "$LEANSRC"/*) (cd "$LEANSRC" && "$LEAN" -c "$out.tmp" "${path#$LEANSRC/}" >/dev/null) && mv "$out.tmp" "$out" ;;
    "$ROOT"/formal/*) cp "$ROOT/formal/.lake/build/ir/${mod//.//}.c" "$out" ;;
    *) cp "$ROOT/server/.lake/build/ir/${mod//.//}.c" "$out" ;;
  esac
}
export -f emit; export B LEANSRC LEAN ROOT
# our own modules are always refreshed
grep -v "$LEANSRC" "$B/closure.txt" | while read -r m p; do rm -f "$B/c/$m.c"; done
xargs -P "$JOBS" -L 1 bash -c 'emit "$0" "$1"' < "$B/closure.txt"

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
mkdir -p "$B/o/uv"
UVSRC="fs-poll idna inet random strscpy strtok thread-common threadpool timer uv-common
  uv-data-getter-setters version unix/async unix/core unix/dl unix/fs unix/getaddrinfo
  unix/getnameinfo unix/loop-watcher unix/loop unix/pipe unix/poll unix/process
  unix/random-devurandom unix/signal unix/stream unix/tcp unix/thread unix/tty unix/udp
  unix/no-proctitle"
for f in $UVSRC; do echo "$UV/src/$f.c $B/o/uv/${f//\//_}.o"; done |
  xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" emcc "-I'"$UV"'/src -D_FILE_OFFSET_BITS=64 -D_LARGEFILE_SOURCE -D_GNU_SOURCE -w"'

echo "== Lean's runtime"
# The single-threaded Emscripten path is not built upstream any more; two small repairs.
mkdir -p "$B/patched/runtime/uv"
sed 's/lean_uv_os_get_group() {/lean_uv_os_get_group(uint64_t) {/' \
  "$LEANSRC/runtime/uv/system.cpp" > "$B/patched/runtime/uv/system.cpp"
mkdir -p "$B/o/rt"
RT="debug thread mpz utf8 object apply exception interrupt memory stackinfo compact init_module io
  hash byteslice platform alloc allocprof sharecommon stack_overflow process object_ref mpn mutex
  libuv uv/net_addr uv/event_loop uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal openssl cadical"
for f in $RT; do
  src=$LEANSRC/runtime/$f.cpp; [ -f "$B/patched/runtime/$f.cpp" ] && src=$B/patched/runtime/$f.cpp
  echo "$src $B/o/rt/${f//\//_}.o"
done | xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" em++ "-std=c++20 -w -include mutex"'

echo "== the modules"
mkdir -p "$B/o/lean"
while read -r m p; do echo "$B/c/$m.c $B/o/lean/$m.o"; done < "$B/closure.txt" |
  xargs -P "$JOBS" -L 1 bash -c 'cc "$0" "$1" emcc "-w"'

echo "== link"
mkdir -p "$HERE/dist"
emcc $FLAGS $INC -c "$HERE/shim.c" -o "$B/o/shim.o"
em++ $FLAGS "$B/o/shim.o" "$B"/o/lean/*.o "$B"/o/rt/*.o "$B"/o/uv/*.o \
  -o "$HERE/dist/graphlang.mjs" \
  -s MODULARIZE=1 -s EXPORT_ES6=1 -s ALLOW_MEMORY_GROWTH=1 -s STACK_SIZE=8MB \
  -s ENVIRONMENT=web,worker,node \
  -s EXPORTED_FUNCTIONS=_graphlang_start,_graphlang_call,_graphlang_store,_malloc,_free \
  -s EXPORTED_RUNTIME_METHODS=stringToNewUTF8,UTF8ToString
ls -l "$HERE/dist"
