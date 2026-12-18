#!/bin/bash
# Checks the WebAssembly evaluator against the native one. Run wasm/build.sh first.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
expected=$(mktemp)
trap 'rm -f "$expected"' EXIT
(cd "$HERE/../server" && lake env lean --run "$HERE/tests/Native.lean" "$HERE/tests/cases.jsonl") > "$expected"
node "$HERE/tests/test_wasm.mjs" "$expected"
