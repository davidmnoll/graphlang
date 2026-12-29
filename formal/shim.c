/* WASM string transport or native storage primitives. */
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

#ifdef __EMSCRIPTEN__
void lean_initialize_runtime_module(void);
lean_object * initialize_graphlang_GraphlangWasm(uint8_t builtin);
lean_object * graphlang_eval(lean_object *);

/* Modules that import anything under `Lean` call this as they start. In a full Lean build it
   also starts the compiler's C++ parts, none of which is linked here. */
void lean_initialize(void) { lean_initialize_runtime_module(); }

/* 0 on success. */
int graphlang_start(void) {
  lean_initialize_runtime_module();
  lean_object * res = initialize_graphlang_GraphlangWasm(1);
  if (!lean_io_result_is_ok(res)) { lean_dec(res); return 1; }
  lean_dec(res);
  lean_io_mark_end_initialization();
  return 0;
}

/* Passes a cursor token and shallow handles. The caller frees the response. */
char * graphlang_call(const char * input, size_t len) {
  lean_object * result = graphlang_eval(lean_mk_string_from_bytes(input, len));
  if (!lean_io_result_is_ok(result)) { lean_dec(result); return NULL; }
  lean_object * out = lean_io_result_get_value(result);
  size_t n = lean_string_size(out);
  char * copy = malloc(n);
  if (copy) memcpy(copy, lean_string_cstr(out), n);
  lean_dec(result);
  return copy;
}

/* The standalone runtime links these even for pure computations. Provide an
   empty process environment, no descriptors, a frozen clock, and trap on exit. */
#include <wasi/api.h>
void emscripten_notify_memory_growth(int index) { /* callers refresh views */ }
_Noreturn void __wasi_proc_exit(__wasi_exitcode_t code) { __builtin_trap(); }
__wasi_errno_t __wasi_environ_sizes_get(__wasi_size_t *count, __wasi_size_t *bytes) {
  *count = *bytes = 0;
  return 0;
}
__wasi_errno_t __wasi_environ_get(uint8_t **vars, uint8_t *buf) { return 0; }
__wasi_errno_t __wasi_clock_time_get(__wasi_clockid_t id, __wasi_timestamp_t precision,
                                     __wasi_timestamp_t *time) { *time = 0; return 0; }
__wasi_errno_t __wasi_fd_close(__wasi_fd_t fd) { return __WASI_ERRNO_BADF; }
__wasi_errno_t __wasi_fd_fdstat_get(__wasi_fd_t fd, __wasi_fdstat_t *stat) { return __WASI_ERRNO_BADF; }
__wasi_errno_t __wasi_fd_read(__wasi_fd_t fd, const __wasi_iovec_t *v, size_t len,
                              __wasi_size_t *n) { return __WASI_ERRNO_BADF; }
__wasi_errno_t __wasi_fd_write(__wasi_fd_t fd, const __wasi_ciovec_t *v, size_t len,
                               __wasi_size_t *n) { return __WASI_ERRNO_BADF; }
__wasi_errno_t __wasi_fd_seek(__wasi_fd_t fd, __wasi_filedelta_t off, __wasi_whence_t whence,
                              __wasi_filesize_t *pos) { return __WASI_ERRNO_BADF; }
#else
#include <errno.h>
#include <stdio.h>
#include <fcntl.h>
#include <unistd.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#include <CommonCrypto/CommonHMAC.h>
#else
#include <openssl/sha.h>
#include <openssl/hmac.h>
#endif

/* SHA-1 is required by the WebSocket opening handshake. */
LEAN_EXPORT lean_obj_res graphlang_sha1(b_lean_obj_arg data) {
  lean_object *out = lean_alloc_sarray(1, 20, 20);
#ifdef __APPLE__
  CC_SHA1(lean_sarray_cptr(data), (CC_LONG)lean_sarray_size(data), lean_sarray_cptr(out));
#else
  if (!SHA1(lean_sarray_cptr(data), lean_sarray_size(data), lean_sarray_cptr(out))) {
    lean_dec(out);
    return lean_io_result_mk_error(lean_decode_io_error(EIO, NULL));
  }
#endif
  return lean_io_result_mk_ok(out);
}

/* The key stays in the caller's native capability. */
LEAN_EXPORT lean_obj_res graphlang_hmac_sha1(b_lean_obj_arg key, b_lean_obj_arg data) {
  lean_object *out = lean_alloc_sarray(1, 20, 20);
#ifdef __APPLE__
  CCHmac(kCCHmacAlgSHA1, lean_sarray_cptr(key), lean_sarray_size(key),
         lean_sarray_cptr(data), lean_sarray_size(data), lean_sarray_cptr(out));
#else
  if (lean_sarray_size(key) > INT_MAX ||
      !HMAC(EVP_sha1(), lean_sarray_cptr(key), (int)lean_sarray_size(key),
            lean_sarray_cptr(data), lean_sarray_size(data), lean_sarray_cptr(out), NULL)) {
    lean_dec(out);
    return lean_io_result_mk_error(lean_decode_io_error(EIO, NULL));
  }
#endif
  return lean_io_result_mk_ok(out);
}

LEAN_EXPORT lean_obj_res graphlang_sha256(b_lean_obj_arg data) {
  size_t n = lean_sarray_size(data);
  const uint8_t *p = lean_sarray_cptr(data);
  lean_object *digest = lean_alloc_sarray(1, 32, 32);
#ifdef __APPLE__
  CC_SHA256_CTX ctx;
  CC_SHA256_Init(&ctx);
  while (n) {
    CC_LONG len = n > UINT32_MAX ? UINT32_MAX : (CC_LONG)n;
    CC_SHA256_Update(&ctx, p, len);
    n -= len;
    p += len;
  }
  CC_SHA256_Final(lean_sarray_cptr(digest), &ctx);
#else
  if (!SHA256(p, n, lean_sarray_cptr(digest))) {
    lean_dec(digest);
    return lean_io_result_mk_error(lean_decode_io_error(EIO, NULL));
  }
#endif
  return lean_io_result_mk_ok(digest);
}

/* Lean IO.FS.Handle owns the FILE*. pread leaves other cursors independent. */
LEAN_EXPORT lean_obj_res graphlang_read_record(b_lean_obj_arg handle, uint64_t index) {
  int fd = fileno((FILE *)lean_get_external_data(handle));
  lean_object *row = lean_alloc_sarray(1, 128, 128);
  size_t done = 0;
  while (done < 128) {
    ssize_t n = pread(fd, lean_sarray_cptr(row) + done, 128 - done, index * 128 + done);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) {
      int err = n ? errno : EIO;
      lean_dec(row);
      return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    done += n;
  }
  return lean_io_result_mk_ok(row);
}

LEAN_EXPORT lean_obj_res graphlang_pread_slice(b_lean_obj_arg handle, uint64_t offset, uint64_t length) {
  int fd = fileno((FILE *)lean_get_external_data(handle));
  size_t len = (size_t)length;
  lean_object *buf = lean_alloc_sarray(1, len, len);
  size_t done = 0;
  while (done < len) {
    ssize_t n = pread(fd, lean_sarray_cptr(buf) + done, len - done, (off_t)(offset + done));
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) {
      int err = n ? errno : EIO;
      lean_dec(buf);
      return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    done += (size_t)n;
  }
  return lean_io_result_mk_ok(buf);
}

LEAN_EXPORT lean_obj_res graphlang_sync(b_lean_obj_arg path, uint8_t full) {
  int fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC);
  if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
  int rc;
#ifdef F_FULLFSYNC
  if (full) {
    do { rc = fcntl(fd, F_FULLFSYNC); } while (rc < 0 && errno == EINTR);
  }
  if (!full || (rc < 0 && (errno == ENOTSUP || errno == EINVAL || errno == ENOTTY)))
#endif
    do { rc = fsync(fd); } while (rc < 0 && errno == EINTR);
  int err = errno;
  close(fd);
  if (rc < 0) return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
  return lean_io_result_mk_ok(lean_box(0));
}
#endif
