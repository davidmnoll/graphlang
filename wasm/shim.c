/* The C surface of the WebAssembly build: start Lean once, then pass strings in and out. */
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

void lean_initialize_runtime_module(void);
lean_object * initialize_graphlang_x2dserver_GraphlangWasm(uint8_t builtin);
lean_object * graphlang_eval(lean_object *);

/* Modules that import anything under `Lean` call this as they start. In a full Lean build it
   also starts the compiler's C++ parts, none of which is linked here. */
void lean_initialize(void) { lean_initialize_runtime_module(); }

/* 0 on success. */
int graphlang_start(void) {
  lean_initialize_runtime_module();
  lean_object * res = initialize_graphlang_x2dserver_GraphlangWasm(1);
  if (!lean_io_result_is_ok(res)) { lean_dec(res); return 1; }
  lean_dec(res);
  lean_io_mark_end_initialization();
  return 0;
}

/* Takes UTF-8 JSON, returns UTF-8 JSON the caller frees. */
char * graphlang_call(const char * input) {
  lean_object * out = graphlang_eval(lean_mk_string(input));
  size_t n = lean_string_size(out);
  char * copy = malloc(n);
  memcpy(copy, lean_string_cstr(out), n);
  lean_dec(out);
  return copy;
}

/* Each WASM instance owns one index. Lean consumes the old reference and returns
   (new index, JSON). Keep the first field alive when releasing the pair. */
lean_object * graphlang_store_empty(lean_object *);
lean_object * graphlang_store_step(lean_object *, lean_object *);
char * graphlang_store(const char * input) {
  static lean_object * state;
  if (!state) state = graphlang_store_empty(lean_mk_string(""));
  lean_object * pair = graphlang_store_step(state, lean_mk_string(input));
  state = lean_ctor_get(pair, 0);
  lean_inc(state);
  lean_object * out = lean_ctor_get(pair, 1);
  size_t n = lean_string_size(out);
  char * copy = malloc(n);
  memcpy(copy, lean_string_cstr(out), n);
  lean_dec(pair);
  return copy;
}
