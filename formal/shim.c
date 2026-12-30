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

/* Self-contained RFC 7693 BLAKE2b and RFC 9106 Argon2id (m=19456, t=2, p=1, len=32).
   Removes OpenSSL >= 3.2 CLI dependency (Ubuntu 24.04 ships OpenSSL 3.0.13)
   and keeps passwords out of process argv. */
static inline uint64_t gl_rotr64(uint64_t x, unsigned n) {
  return (x >> n) | (x << (64 - n));
}

static inline uint64_t gl_load64_le(const uint8_t *p) {
  return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24) |
         ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
}

static inline void gl_store32_le(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static inline void gl_store64_le(uint8_t *p, uint64_t v) {
  p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
  p[4] = (uint8_t)(v >> 32); p[5] = (uint8_t)(v >> 40); p[6] = (uint8_t)(v >> 48); p[7] = (uint8_t)(v >> 56);
}

typedef struct {
  uint64_t h[8];
  uint64_t t[2];
  uint8_t buf[128];
  size_t buflen;
  size_t outlen;
} gl_blake2b_ctx;

static const uint64_t gl_b2b_iv[8] = {
  0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
  0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t gl_b2b_sigma[12][16] = {
  { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
  {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3},
  {11, 8,12, 0, 5, 2,15,13,10,14, 3, 6, 7, 1, 9, 4},
  { 7, 9, 3, 1,13,12,11,14, 2, 6, 5,10, 4, 0,15, 8},
  { 9, 0, 5, 7, 2, 4,10,15,14, 1,11,12, 6, 8, 3,13},
  { 2,12, 6,10, 0,11, 8, 3, 4,13, 7, 5,15,14, 1, 9},
  {12, 5, 1,15,14,13, 4,10, 0, 7, 6, 3, 9, 2, 8,11},
  {13,11, 7,14,12, 1, 3, 9, 5, 0,15, 4, 8, 6, 2,10},
  { 6,15,14, 9,11, 3, 0, 8,12, 2,13, 7, 1, 4,10, 5},
  {10, 2, 8, 4, 7, 6, 1, 5,15,11, 9,14, 3,12,13, 0},
  { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
  {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3}
};

static void gl_blake2b_compress(gl_blake2b_ctx *c, const uint8_t block[128], int last) {
  uint64_t v[16], m[16];
  for (int i = 0; i < 8; i++) { v[i] = c->h[i]; v[i + 8] = gl_b2b_iv[i]; }
  v[12] ^= c->t[0];
  v[13] ^= c->t[1];
  if (last) v[14] = ~v[14];
  for (int i = 0; i < 16; i++) m[i] = gl_load64_le(block + 8 * i);
#define GL_B2B_G(a, b, cc, d, x, y) do { \
    v[a] += v[b] + (x); v[d] = gl_rotr64(v[d] ^ v[a], 32); \
    v[cc] += v[d];      v[b] = gl_rotr64(v[b] ^ v[cc], 24); \
    v[a] += v[b] + (y); v[d] = gl_rotr64(v[d] ^ v[a], 16); \
    v[cc] += v[d];      v[b] = gl_rotr64(v[b] ^ v[cc], 63); \
  } while (0)
  for (int r = 0; r < 12; r++) {
    const uint8_t *s = gl_b2b_sigma[r];
    GL_B2B_G(0, 4,  8, 12, m[s[ 0]], m[s[ 1]]);
    GL_B2B_G(1, 5,  9, 13, m[s[ 2]], m[s[ 3]]);
    GL_B2B_G(2, 6, 10, 14, m[s[ 4]], m[s[ 5]]);
    GL_B2B_G(3, 7, 11, 15, m[s[ 6]], m[s[ 7]]);
    GL_B2B_G(0, 5, 10, 15, m[s[ 8]], m[s[ 9]]);
    GL_B2B_G(1, 6, 11, 12, m[s[10]], m[s[11]]);
    GL_B2B_G(2, 7,  8, 13, m[s[12]], m[s[13]]);
    GL_B2B_G(3, 4,  9, 14, m[s[14]], m[s[15]]);
  }
#undef GL_B2B_G
  for (int i = 0; i < 8; i++) c->h[i] ^= v[i] ^ v[i + 8];
}

static void gl_blake2b_init(gl_blake2b_ctx *c, size_t outlen) {
  for (int i = 0; i < 8; i++) c->h[i] = gl_b2b_iv[i];
  c->h[0] ^= 0x01010000ULL ^ (uint64_t)outlen;
  c->t[0] = 0; c->t[1] = 0; c->buflen = 0; c->outlen = outlen;
}

static void gl_blake2b_update(gl_blake2b_ctx *c, const uint8_t *in, size_t len) {
  for (size_t i = 0; i < len; i++) {
    if (c->buflen == 128) {
      c->t[0] += 128;
      if (c->t[0] < 128) c->t[1]++;
      gl_blake2b_compress(c, c->buf, 0);
      c->buflen = 0;
    }
    c->buf[c->buflen++] = in[i];
  }
}

static void gl_blake2b_final(gl_blake2b_ctx *c, uint8_t *out) {
  c->t[0] += c->buflen;
  if (c->t[0] < c->buflen) c->t[1]++;
  while (c->buflen < 128) c->buf[c->buflen++] = 0;
  gl_blake2b_compress(c, c->buf, 1);
  uint8_t tmp[64];
  for (int i = 0; i < 8; i++) gl_store64_le(tmp + 8 * i, c->h[i]);
  memcpy(out, tmp, c->outlen);
}

static void gl_blake2b_long(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
  uint8_t len_le[4];
  gl_store32_le(len_le, (uint32_t)outlen);
  gl_blake2b_ctx ctx;
  if (outlen <= 64) {
    gl_blake2b_init(&ctx, outlen);
    gl_blake2b_update(&ctx, len_le, 4);
    gl_blake2b_update(&ctx, in, inlen);
    gl_blake2b_final(&ctx, out);
    return;
  }
  uint8_t v[64];
  gl_blake2b_init(&ctx, 64);
  gl_blake2b_update(&ctx, len_le, 4);
  gl_blake2b_update(&ctx, in, inlen);
  gl_blake2b_final(&ctx, v);
  memcpy(out, v, 32);
  size_t pos = 32;
  size_t rem = outlen - 32;
  while (rem > 64) {
    gl_blake2b_init(&ctx, 64);
    gl_blake2b_update(&ctx, v, 64);
    gl_blake2b_final(&ctx, v);
    memcpy(out + pos, v, 32);
    pos += 32;
    rem -= 32;
  }
  gl_blake2b_init(&ctx, rem);
  gl_blake2b_update(&ctx, v, 64);
  gl_blake2b_final(&ctx, out + pos);
}

static inline uint64_t gl_fblamka(uint64_t x, uint64_t y) {
  return x + y + 2ULL * (uint64_t)(uint32_t)x * (uint64_t)(uint32_t)y;
}

#define GL_ARGON2_GB(a, b, c, d) do { \
  a = gl_fblamka(a, b); d = gl_rotr64(d ^ a, 32); \
  c = gl_fblamka(c, d); b = gl_rotr64(b ^ c, 24); \
  a = gl_fblamka(a, b); d = gl_rotr64(d ^ a, 16); \
  c = gl_fblamka(c, d); b = gl_rotr64(b ^ c, 63); \
} while (0)

#define GL_ARGON2_P(v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15) do { \
  GL_ARGON2_GB(v0, v4,  v8, v12); GL_ARGON2_GB(v1, v5,  v9, v13); \
  GL_ARGON2_GB(v2, v6, v10, v14); GL_ARGON2_GB(v3, v7, v11, v15); \
  GL_ARGON2_GB(v0, v5, v10, v15); GL_ARGON2_GB(v1, v6, v11, v12); \
  GL_ARGON2_GB(v2, v7,  v8, v13); GL_ARGON2_GB(v3, v4,  v9, v14); \
} while (0)

static void gl_argon2_fill_block(const uint64_t prev[128], const uint64_t ref[128],
                                 uint64_t next[128], int with_xor) {
  uint64_t r[128], z[128];
  for (int i = 0; i < 128; i++) r[i] = z[i] = prev[i] ^ ref[i];
  for (int i = 0; i < 8; i++) {
    uint64_t *row = z + 16 * i;
    GL_ARGON2_P(row[0],row[1],row[2],row[3],row[4],row[5],row[6],row[7],
                row[8],row[9],row[10],row[11],row[12],row[13],row[14],row[15]);
  }
  for (int i = 0; i < 8; i++) {
    int c = 2 * i;
    GL_ARGON2_P(z[c],    z[c+1],   z[c+16], z[c+17], z[c+32], z[c+33], z[c+48],  z[c+49],
                z[c+64], z[c+65],  z[c+80], z[c+81], z[c+96], z[c+97], z[c+112], z[c+113]);
  }
  if (with_xor) {
    for (int i = 0; i < 128; i++) next[i] ^= r[i] ^ z[i];
  } else {
    for (int i = 0; i < 128; i++) next[i] = r[i] ^ z[i];
  }
}

LEAN_EXPORT lean_obj_res graphlang_argon2id(b_lean_obj_arg pass, b_lean_obj_arg salt) {
  const uint32_t lanes = 1, outlen = 32, m_cost = 19456, t_cost = 2, version = 0x13, type = 2;
  const uint32_t q = m_cost, seg_len = q / 4;
  size_t pass_len = lean_sarray_size(pass);
  size_t salt_len = lean_sarray_size(salt);
  if (pass_len > 4096 || salt_len > 4096)
    return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));

  /* H0 = BLAKE2b-64(p, T, m, t, v, y, |P|, P, |S|, S, |K|=0, |X|=0) */
  uint8_t h0[64], le[4];
  gl_blake2b_ctx ctx;
  gl_blake2b_init(&ctx, 64);
  uint32_t hdr[6] = {lanes, outlen, m_cost, t_cost, version, type};
  for (int i = 0; i < 6; i++) { gl_store32_le(le, hdr[i]); gl_blake2b_update(&ctx, le, 4); }
  gl_store32_le(le, (uint32_t)pass_len); gl_blake2b_update(&ctx, le, 4);
  gl_blake2b_update(&ctx, lean_sarray_cptr(pass), pass_len);
  gl_store32_le(le, (uint32_t)salt_len); gl_blake2b_update(&ctx, le, 4);
  gl_blake2b_update(&ctx, lean_sarray_cptr(salt), salt_len);
  gl_store32_le(le, 0);
  gl_blake2b_update(&ctx, le, 4);
  gl_blake2b_update(&ctx, le, 4);
  gl_blake2b_final(&ctx, h0);

  uint64_t (*mem)[128] = calloc(q, 1024);
  if (!mem) return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));

  /* Initialize B[0] and B[1] */
  uint8_t h0_seed[72], blk_bytes[1024];
  memcpy(h0_seed, h0, 64);
  gl_store32_le(h0_seed + 68, 0); /* lane = 0 */
  for (uint32_t b = 0; b < 2; b++) {
    gl_store32_le(h0_seed + 64, b);
    gl_blake2b_long(blk_bytes, 1024, h0_seed, 72);
    for (int i = 0; i < 128; i++) mem[b][i] = gl_load64_le(blk_bytes + 8 * i);
  }

  uint64_t zero_blk[128], input_blk[128], tmp_blk[128], addr_blk[128];
  memset(zero_blk, 0, sizeof(zero_blk));

  for (uint32_t p = 0; p < t_cost; p++) {
    for (uint32_t sl = 0; sl < 4; sl++) {
      int data_indep = (p == 0 && sl < 2);
      uint64_t addr_counter = 0;
      if (data_indep) {
        memset(input_blk, 0, sizeof(input_blk));
        input_blk[0] = p;
        input_blk[1] = 0;
        input_blk[2] = sl;
        input_blk[3] = q;
        input_blk[4] = t_cost;
        input_blk[5] = type;
      }
      uint32_t start_idx = (p == 0 && sl == 0) ? 2 : 0;
      if (data_indep && start_idx == 2) {
        input_blk[6] = ++addr_counter;
        gl_argon2_fill_block(zero_blk, input_blk, tmp_blk, 0);
        gl_argon2_fill_block(zero_blk, tmp_blk, addr_blk, 0);
      }
      for (uint32_t idx = start_idx; idx < seg_len; idx++) {
        uint32_t curr = sl * seg_len + idx;
        uint32_t prev = (curr == 0) ? (q - 1) : (curr - 1);
        uint32_t j1;
        if (data_indep) {
          if (idx % 128 == 0) {
            input_blk[6] = ++addr_counter;
            gl_argon2_fill_block(zero_blk, input_blk, tmp_blk, 0);
            gl_argon2_fill_block(zero_blk, tmp_blk, addr_blk, 0);
          }
          j1 = (uint32_t)addr_blk[idx % 128];
        } else {
          j1 = (uint32_t)mem[prev][0];
        }
        uint32_t ref_area = (p == 0) ? (sl * seg_len + idx - 1) : (q - seg_len + idx - 1);
        uint64_t rel = j1;
        rel = (rel * rel) >> 32;
        rel = (uint64_t)ref_area - 1ULL - (((uint64_t)ref_area * rel) >> 32);
        uint32_t start_pos = (p == 0 || sl == 3) ? 0 : (sl + 1) * seg_len;
        uint32_t ref_idx = (start_pos + (uint32_t)rel) % q;
        gl_argon2_fill_block(mem[prev], mem[ref_idx], mem[curr], p > 0);
      }
    }
  }

  for (int i = 0; i < 128; i++) gl_store64_le(blk_bytes + 8 * i, mem[q - 1][i]);
  memset(mem, 0, (size_t)q * 1024);
  free(mem);

  lean_object *out = lean_alloc_sarray(1, outlen, outlen);
  gl_blake2b_long(lean_sarray_cptr(out), outlen, blk_bytes, 1024);
  memset(blk_bytes, 0, sizeof(blk_bytes));
  memset(h0, 0, sizeof(h0));
  memset(h0_seed, 0, sizeof(h0_seed));
  return lean_io_result_mk_ok(out);
}
#endif
