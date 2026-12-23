.PHONY: all build test wasm test-wasm
all: wasm

build:
	cd formal && lake build graphlang

wasm: build
	./wasm/build.sh --built

test test-wasm: wasm
	./wasm/test.sh
