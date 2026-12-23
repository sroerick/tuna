/*
 * tcvm-gpu-helper (WT1 persistent stdio protocol)
 *
 * Spawned by the native Tuna host rim (core/tcvm_host_x64 host_gpu_code) as
 *   TCVM_GPU_HELPER=/path/to/tcvm-gpu-helper  (default ./tcvm-gpu-helper)
 *
 * Request on stdin:  [u8 op_id][WT1 tree]
 *   op_id 32=gpu.alloc 33=gpu.free 34=gpu.upload 35=gpu.upload_file
 *         36=gpu.download 37=gpu.load_ptx 38=gpu.launch 39=gpu.gemm
 *   (legacy 19..26 are also accepted and mapped to 32..39)
 * WT1 tree tags (little-endian):
 *   0 = leaf
 *   1 = stem(child)
 *   2 = fork(left,right)
 *   3 = int(i64)
 *   4 = bytes(u32 len, len bytes)
 *
 * Response on stdout for sync ops (19..24):
 *   [u8 status: 0=ok 1=err][u8 kind: 0=leaf 1=int 2=bytes][u32 len][payload]
 *   int payload is 8-byte signed little-endian.
 * Ops 25 (launch) and 26 (gemm) are fire-and-forget: no response is written;
 * errors go to stderr. Since the helper executes sequentially, subsequent sync
 * ops observe prior launches/gemms in stream order.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef unsigned long long CUdeviceptr;
typedef void *cublasHandle_t;
typedef int cublasStatus_t;

static void *cuda_lib = NULL;
static void *cublas_lib = NULL;

static CUresult (*p_cuInit)(unsigned int);
static CUresult (*p_cuDeviceGet)(CUdevice *, int);
static CUresult (*p_cuDevicePrimaryCtxRetain)(CUcontext *, CUdevice);
static CUresult (*p_cuCtxSetCurrent)(CUcontext);
static CUresult (*p_cuMemAlloc)(CUdeviceptr *, size_t);
static CUresult (*p_cuMemFree)(CUdeviceptr);
static CUresult (*p_cuMemcpyHtoD)(CUdeviceptr, const void *, size_t);
static CUresult (*p_cuMemcpyDtoH)(void *, CUdeviceptr, size_t);
static CUresult (*p_cuModuleLoadData)(CUmodule *, const void *);
static CUresult (*p_cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
static CUresult (*p_cuLaunchKernel)(CUfunction, unsigned int, unsigned int,
                                    unsigned int, unsigned int, unsigned int,
                                    unsigned int, unsigned int, void *, void **,
                                    void **);
static CUresult (*p_cuGetErrorString)(CUresult, const char **);
static cublasStatus_t (*p_cublasCreate)(cublasHandle_t *);
static cublasStatus_t (*p_cublasSgemm)(cublasHandle_t, int, int, int, int, int,
                                       const float *, const float *, int,
                                       const float *, int, const float *, float *,
                                       int);

static CUcontext ctx = NULL;
static cublasHandle_t cublas = NULL;
static int verbose = 0;

#define MAX_BUFS 65536
static CUdeviceptr buf_ptr[MAX_BUFS];
static size_t buf_len[MAX_BUFS];

#define MAX_MODS 4096
static CUmodule mods[MAX_MODS];

static void *need_sym(void *lib, const char *name) {
  void *s = dlsym(lib, name);
  if (!s) {
    fprintf(stderr, "tcvm-gpu-helper: missing symbol %s: %s\n", name, dlerror());
    exit(1);
  }
  return s;
}

static void load_libs(void) {
  const char *cuda_names[] = {"libcuda.so.1", "/usr/lib/x86_64-linux-gnu/libcuda.so.1",
                              "/usr/local/cuda/lib64/libcuda.so.1", NULL};
  for (int i = 0; cuda_names[i]; i++) {
    cuda_lib = dlopen(cuda_names[i], RTLD_NOW | RTLD_GLOBAL);
    if (cuda_lib)
      break;
  }
  if (!cuda_lib) {
    fprintf(stderr, "tcvm-gpu-helper: cannot load libcuda: %s\n", dlerror());
    exit(1);
  }
  *(void **)&p_cuInit = need_sym(cuda_lib, "cuInit");
  *(void **)&p_cuDeviceGet = need_sym(cuda_lib, "cuDeviceGet");
  *(void **)&p_cuDevicePrimaryCtxRetain =
      need_sym(cuda_lib, "cuDevicePrimaryCtxRetain");
  *(void **)&p_cuCtxSetCurrent = need_sym(cuda_lib, "cuCtxSetCurrent");
  *(void **)&p_cuMemAlloc = need_sym(cuda_lib, "cuMemAlloc_v2");
  *(void **)&p_cuMemFree = need_sym(cuda_lib, "cuMemFree_v2");
  *(void **)&p_cuMemcpyHtoD = need_sym(cuda_lib, "cuMemcpyHtoD_v2");
  *(void **)&p_cuMemcpyDtoH = need_sym(cuda_lib, "cuMemcpyDtoH_v2");
  *(void **)&p_cuModuleLoadData = need_sym(cuda_lib, "cuModuleLoadData");
  *(void **)&p_cuModuleGetFunction = need_sym(cuda_lib, "cuModuleGetFunction");
  *(void **)&p_cuLaunchKernel = need_sym(cuda_lib, "cuLaunchKernel");
  *(void **)&p_cuGetErrorString = need_sym(cuda_lib, "cuGetErrorString");

  const char *cublas_names[] = {"libcublas.so.12", "libcublas.so.13",
                                "libcublas.so", "/usr/local/cuda/lib64/libcublas.so.12",
                                NULL};
  for (int i = 0; cublas_names[i]; i++) {
    cublas_lib = dlopen(cublas_names[i], RTLD_NOW | RTLD_GLOBAL);
    if (cublas_lib)
      break;
  }
  if (!cublas_lib) {
    fprintf(stderr, "tcvm-gpu-helper: cannot load libcublas: %s\n", dlerror());
    exit(1);
  }
  *(void **)&p_cublasCreate = need_sym(cublas_lib, "cublasCreate_v2");
  *(void **)&p_cublasSgemm = need_sym(cublas_lib, "cublasSgemm_v2");
}

static const char *cu_err(CUresult r) {
  const char *s = NULL;
  if (p_cuGetErrorString)
    p_cuGetErrorString(r, &s);
  return s ? s : "cuda error";
}

static int init_cuda(void) {
  CUresult r;
  if (ctx)
    return 0;
  load_libs();
  r = p_cuInit(0);
  if (r) {
    fprintf(stderr, "tcvm-gpu-helper: cuInit failed %d: %s\n", r, cu_err(r));
    return -1;
  }
  CUdevice dev;
  r = p_cuDeviceGet(&dev, 0);
  if (r) {
    fprintf(stderr, "tcvm-gpu-helper: cuDeviceGet failed %d: %s\n", r, cu_err(r));
    return -1;
  }
  r = p_cuDevicePrimaryCtxRetain(&ctx, dev);
  if (r) {
    fprintf(stderr, "tcvm-gpu-helper: primary ctx failed %d: %s\n", r, cu_err(r));
    return -1;
  }
  r = p_cuCtxSetCurrent(ctx);
  if (r) {
    fprintf(stderr, "tcvm-gpu-helper: set current ctx failed %d: %s\n", r, cu_err(r));
    return -1;
  }
  if (p_cublasCreate(&cublas) != 0) {
    fprintf(stderr, "tcvm-gpu-helper: cublasCreate failed\n");
    return -1;
  }
  return 0;
}

static int read_exact(int fd, void *buf, size_t n) {
  uint8_t *p = buf;
  size_t got = 0;
  while (got < n) {
    ssize_t r = read(fd, p + got, n - got);
    if (r == 0)
      return -1;
    if (r < 0) {
      if (errno == EINTR)
        continue;
      return -1;
    }
    got += (size_t)r;
  }
  return 0;
}

/* Buffered stdin reader: WT1 request trees are parsed tag-by-tag; reading
 * one byte per read(2) syscall made parsing dominate GPU inference time.
 * Keep a 64 KiB pipe buffer and parse directly from it. File reads still use
 * read_exact() above. */
#define WT1_IN_BUF_SIZE 65536u
static uint8_t wt1_in_buf[WT1_IN_BUF_SIZE];
static size_t wt1_in_pos = 0;
static size_t wt1_in_len = 0;

static int wt1_read_exact(void *buf, size_t n) {
  uint8_t *p = (uint8_t *)buf;
  while (n > 0) {
    if (wt1_in_pos >= wt1_in_len) {
      ssize_t r;
      do {
        r = read(0, wt1_in_buf, WT1_IN_BUF_SIZE);
      } while (r < 0 && errno == EINTR);
      if (r <= 0)
        return -1;
      wt1_in_pos = 0;
      wt1_in_len = (size_t)r;
    }
    size_t avail = wt1_in_len - wt1_in_pos;
    size_t take = avail < n ? avail : n;
    memcpy(p, wt1_in_buf + wt1_in_pos, take);
    p += take;
    wt1_in_pos += take;
    n -= take;
  }
  return 0;
}

static int write_exact(int fd, const void *buf, size_t n) {
  const uint8_t *p = buf;
  size_t sent = 0;
  while (sent < n) {
    ssize_t r = write(fd, p + sent, n - sent);
    if (r < 0) {
      if (errno == EINTR)
        continue;
      return -1;
    }
    sent += (size_t)r;
  }
  return 0;
}

static uint32_t rd32(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) |
         ((uint32_t)p[3] << 24);
}

static uint64_t rd64(const uint8_t *p) {
  return (uint64_t)rd32(p) | ((uint64_t)rd32(p + 4) << 32);
}

static void put32(uint8_t *p, uint32_t v) {
  p[0] = v & 255;
  p[1] = (v >> 8) & 255;
  p[2] = (v >> 16) & 255;
  p[3] = (v >> 24) & 255;
}

static void put64(uint8_t *p, uint64_t v) {
  put32(p, (uint32_t)(v & 0xffffffffu));
  put32(p + 4, (uint32_t)(v >> 32));
}

/* ── WT1 tree decoding ───────────────────────────────────────────────────── */

typedef struct Node {
  uint8_t tag; /* 0 leaf, 1 stem, 2 fork, 3 int, 4 bytes */
  struct Node *l;
  struct Node *r;
  int64_t i;
  uint8_t *b;
  uint32_t n;
} Node;

/* Per-request node arena + payload tracker. The host sends one WT1 tree per
 * primitive; parsing used to calloc/free every tree node individually. Reset
 * the arena after each request instead, and free only byte payloads. */
typedef struct PayloadAlloc {
  void *ptr;
  struct PayloadAlloc *next;
} PayloadAlloc;

#define NODE_CHUNK_SIZE 4096u
typedef struct NodeChunk {
  Node nodes[NODE_CHUNK_SIZE];
  struct NodeChunk *next;
} NodeChunk;

static NodeChunk *node_chunks = NULL;
static NodeChunk *node_cur = NULL;
static size_t node_cur_used = NODE_CHUNK_SIZE;
static PayloadAlloc *payload_list = NULL;

static Node *node_new(uint8_t tag) {
  if (!node_cur || node_cur_used >= NODE_CHUNK_SIZE) {
    if (node_cur && node_cur->next) {
      node_cur = node_cur->next;
    } else {
      NodeChunk *chunk = (NodeChunk *)calloc(1, sizeof(NodeChunk));
      if (!chunk)
        return NULL;
      if (!node_chunks) {
        node_chunks = chunk;
      } else {
        NodeChunk *tail = node_chunks;
        while (tail->next)
          tail = tail->next;
        tail->next = chunk;
      }
      node_cur = chunk;
    }
    node_cur_used = 0;
  }
  Node *n = &node_cur->nodes[node_cur_used++];
  memset(n, 0, sizeof(*n));
  n->tag = tag;
  return n;
}

static void track_payload(void *ptr) {
  if (!ptr)
    return;
  PayloadAlloc *p = (PayloadAlloc *)malloc(sizeof(PayloadAlloc));
  if (!p) {
    fprintf(stderr, "tcvm-gpu-helper: payload tracker oom\n");
    exit(1);
  }
  p->ptr = ptr;
  p->next = payload_list;
  payload_list = p;
}

static void request_reset(void) {
  while (payload_list) {
    PayloadAlloc *p = payload_list;
    payload_list = p->next;
    free(p->ptr);
    free(p);
  }
  node_cur = node_chunks;
  node_cur_used = 0;
}

static void node_free(Node *n) {
  (void)n;
}

static Node *parse_node(void) {
  uint8_t tag;
  if (wt1_read_exact(&tag, 1) < 0)
    return NULL;
  Node *n = node_new(tag);
  if (!n)
    return NULL;
  if (tag == 0) {
    return n;
  }
  if (tag == 1) {
    n->l = parse_node();
    if (!n->l) {
      node_free(n);
      return NULL;
    }
    return n;
  }
  if (tag == 2) {
    n->l = parse_node();
    n->r = parse_node();
    if (!n->l || !n->r) {
      node_free(n);
      return NULL;
    }
    return n;
  }
  if (tag == 3) {
    uint8_t b[8];
    if (wt1_read_exact(b, 8) < 0) {
      node_free(n);
      return NULL;
    }
    n->i = (int64_t)rd64(b);
    return n;
  }
  if (tag == 4) {
    uint8_t lb[4];
    if (wt1_read_exact(lb, 4) < 0) {
      node_free(n);
      return NULL;
    }
    uint32_t len = rd32(lb);
    if (len > 512u * 1024u * 1024u) {
      node_free(n);
      return NULL;
    }
    n->n = len;
    n->b = len ? (uint8_t *)malloc(len) : NULL;
    if (len && !n->b) {
      node_free(n);
      return NULL;
    }
    track_payload(n->b);
    if (len && wt1_read_exact(n->b, len) < 0) {
      node_free(n);
      return NULL;
    }
    return n;
  }
  node_free(n);
  return NULL;
}

static int node_is_leaf(Node *n) { return n && n->tag == 0; }
static int node_is_fork(Node *n) { return n && n->tag == 2; }
static int node_is_int(Node *n) { return n && n->tag == 3; }
static int node_is_bytes(Node *n) { return n && n->tag == 4; }

static int unpack_pair(Node *n, Node **a, Node **b) {
  if (!node_is_fork(n))
    return -1;
  *a = n->l;
  *b = n->r;
  return 0;
}

static int take_arg(Node **rest, Node **out) {
  Node *n = *rest;
  if (!node_is_fork(n))
    return -1;
  *out = n->l;
  *rest = n->r;
  return 0;
}

static int decode_bit(Node *bit, int *out) {
  if (!bit)
    return -1;
  if (bit->tag == 0) {
    *out = 0;
    return 0;
  }
  if (bit->tag == 1 && bit->l && bit->l->tag == 0 && !bit->l->l &&
      !bit->l->r) {
    *out = 1;
    return 0;
  }
  return -1;
}

/* Accept either a decoded ext_int node (tag 3) or Tuna's canonical
 * zigzag bit-list tree (Fork(bit, rest)... Leaf), which is how TPK3 stores
 * integer literals. */
static int expect_int(Node *n, int64_t *out) {
  if (!n)
    return -1;
  if (n->tag == 3) {
    *out = n->i;
    return 0;
  }
  uint64_t raw = 0;
  int shift = 0;
  Node *cur = n;
  while (cur && cur->tag == 2) {
    if (shift >= 64)
      return -1;
    int bit;
    if (decode_bit(cur->l, &bit) < 0)
      return -1;
    if (bit)
      raw |= ((uint64_t)1 << shift);
    shift++;
    cur = cur->r;
  }
  if (!cur || cur->tag != 0)
    return -1;
  int64_t v;
  if (raw & 1)
    v = -(int64_t)(raw >> 1) - 1;
  else
    v = (int64_t)(raw >> 1);
  *out = v;
  return 0;
}

static int decode_byte_tree(Node *n, uint8_t *out) {
  if (!n)
    return -1;
  if (n->tag == 3) {
    int64_t v = n->i;
    if (v < 0 || v > 255)
      return -1;
    *out = (uint8_t)v;
    return 0;
  }
  uint32_t acc = 0;
  int shift = 0;
  Node *cur = n;
  while (cur && cur->tag == 2) {
    if (shift >= 8)
      return -1;
    int bit;
    if (decode_bit(cur->l, &bit) < 0)
      return -1;
    if (bit)
      acc |= (1u << shift);
    shift++;
    cur = cur->r;
  }
  if (!cur || cur->tag != 0)
    return -1;
  *out = (uint8_t)acc;
  return 0;
}

/* Accept either an ext_bytes node (tag 4) or Tuna's canonical bytes tree
 * (Fork(byte_bit_tree, rest)... Leaf).  Decoded bytes are cached in the Node
 * so node_free releases them with the rest of the request tree. */
static int expect_bytes(Node *n, uint8_t **p, uint32_t *len) {
  if (!n)
    return -1;
  if (n->tag == 4) {
    *p = n->b;
    *len = n->n;
    return 0;
  }
  if (n->tag == 0) {
    *p = NULL;
    *len = 0;
    return 0;
  }
  if (n->tag != 2)
    return -1;
  uint32_t count = 0;
  for (Node *cur = n; cur && cur->tag == 2; cur = cur->r)
    count++;
  uint8_t *buf = count ? (uint8_t *)malloc(count) : NULL;
  if (count && !buf)
    return -1;
  uint32_t i = 0;
  Node *cur = n;
  while (cur && cur->tag == 2) {
    if (decode_byte_tree(cur->l, &buf[i]) < 0) {
      free(buf);
      return -1;
    }
    i++;
    cur = cur->r;
  }
  if (!cur || cur->tag != 0) {
    free(buf);
    return -1;
  }
  n->b = buf;
  n->n = count;
  track_payload(buf);
  *p = buf;
  *len = count;
  return 0;
}

static int unpack_triple(Node *n, Node **a, Node **b, Node **c) {
  if (!node_is_fork(n))
    return -1;
  *a = n->l;
  Node *rest = n->r;
  if (!node_is_fork(rest))
    return -1;
  *b = rest->l;
  *c = rest->r;
  return 0;
}

/* ── WT1 responses ───────────────────────────────────────────────────────── */

static int wt1_status_resp(uint8_t status, uint8_t kind, const void *data,
                           uint32_t len) {
  uint8_t hdr[6];
  hdr[0] = status;
  hdr[1] = kind;
  put32(hdr + 2, len);
  if (write_exact(1, hdr, 6) < 0)
    return -1;
  if (len && write_exact(1, data, len) < 0)
    return -1;
  return 0;
}

static int resp_leaf(void) { return wt1_status_resp(0, 0, NULL, 0); }

static int resp_int(int64_t v) {
  uint8_t b[8];
  put64(b, (uint64_t)v);
  return wt1_status_resp(0, 1, b, 8);
}

static int resp_bytes(const void *data, uint32_t len) {
  return wt1_status_resp(0, 2, data, len);
}

static int resp_err(const char *msg) {
  if (verbose)
    fprintf(stderr, "tcvm-gpu-helper error: %s\n", msg);
  return wt1_status_resp(1, 2, msg, (uint32_t)strlen(msg));
}

static void async_log(const char *msg) {
  fprintf(stderr, "tcvm-gpu-helper async error: %s\n", msg);
}

/* ── GPU ops ─────────────────────────────────────────────────────────────── */

static int handle_alloc(Node *arg) {
  int64_t sz;
  if (expect_int(arg, &sz) < 0 || sz < 0) {
    resp_err("alloc bad arg");
    return 0;
  }
  if (init_cuda() < 0) {
    resp_err("cuda init failed");
    return 0;
  }
  int id = 1;
  while (id < MAX_BUFS && buf_ptr[id])
    id++;
  if (id >= MAX_BUFS) {
    resp_err("alloc table full");
    return 0;
  }
  CUdeviceptr ptr = 0;
  CUresult r = p_cuMemAlloc(&ptr, (size_t)sz);
  if (r) {
    char m[128];
    snprintf(m, sizeof(m), "cuMemAlloc: %s", cu_err(r));
    resp_err(m);
    return 0;
  }
  buf_ptr[id] = ptr;
  buf_len[id] = (size_t)sz;
  resp_int(id);
  return 0;
}

static int handle_free(Node *arg) {
  int64_t id64;
  if (expect_int(arg, &id64) < 0 || id64 <= 0 || id64 >= MAX_BUFS ||
      !buf_ptr[id64]) {
    resp_err("free bad id");
    return 0;
  }
  p_cuMemFree(buf_ptr[id64]);
  buf_ptr[id64] = 0;
  buf_len[id64] = 0;
  return resp_leaf();
}

static int handle_upload(Node *root) {
  Node *r = root;
  Node *a_id, *a_off, *a_data;
  if (take_arg(&r, &a_id) < 0 || take_arg(&r, &a_off) < 0) {
    resp_err("upload short");
    return 0;
  }
  a_data = r;
  int64_t id64, off64;
  uint8_t *data;
  uint32_t len;
  if (expect_int(a_id, &id64) < 0 || expect_int(a_off, &off64) < 0 ||
      expect_bytes(a_data, &data, &len) < 0 || off64 < 0) {
    resp_err("upload bad arg");
    return 0;
  }
  if (id64 <= 0 || id64 >= MAX_BUFS || !buf_ptr[id64]) {
    resp_err("upload bad id");
    return 0;
  }
  if ((size_t)off64 + len > buf_len[id64]) {
    resp_err("upload out of bounds");
    return 0;
  }
  CUresult rc = p_cuMemcpyHtoD(buf_ptr[id64] + (size_t)off64, data, len);
  if (rc) {
    char m[128];
    snprintf(m, sizeof(m), "cuMemcpyHtoD: %s", cu_err(rc));
    resp_err(m);
    return 0;
  }
  return resp_leaf();
}

static int handle_upload_file(Node *root) {
  Node *r = root;
  Node *a_id, *a_dst, *a_path, *a_src, *a_len;
  if (take_arg(&r, &a_id) < 0 || take_arg(&r, &a_dst) < 0 ||
      take_arg(&r, &a_path) < 0 || take_arg(&r, &a_src) < 0) {
    resp_err("upload_file short");
    return 0;
  }
  a_len = r;
  int64_t id64, dst64, src64, len64;
  uint8_t *pathp;
  uint32_t path_len;
  if (expect_int(a_id, &id64) < 0 || expect_int(a_dst, &dst64) < 0 ||
      expect_bytes(a_path, &pathp, &path_len) < 0 ||
      expect_int(a_src, &src64) < 0 || expect_int(a_len, &len64) < 0 ||
      dst64 < 0 || src64 < 0 || len64 < 0) {
    resp_err("upload_file bad arg");
    return 0;
  }
  if (id64 <= 0 || id64 >= MAX_BUFS || !buf_ptr[id64]) {
    resp_err("upload_file bad id");
    return 0;
  }
  if ((size_t)dst64 + (size_t)len64 > buf_len[id64]) {
    resp_err("upload_file out of bounds");
    return 0;
  }
  if (path_len == 0 || path_len >= 4096) {
    resp_err("upload_file path too long");
    return 0;
  }
  char path[4096];
  memcpy(path, pathp, path_len);
  path[path_len] = 0;
  int fd = open(path, O_RDONLY);
  if (fd < 0) {
    resp_err("upload_file open failed");
    return 0;
  }
  if (lseek(fd, (off_t)src64, SEEK_SET) < 0) {
    close(fd);
    resp_err("upload_file seek failed");
    return 0;
  }
  uint32_t len = (uint32_t)len64;
  uint8_t *tmp = len ? (uint8_t *)malloc(len) : NULL;
  if (len && !tmp) {
    close(fd);
    resp_err("upload_file oom");
    return 0;
  }
  if (len && read_exact(fd, tmp, len) < 0) {
    free(tmp);
    close(fd);
    resp_err("upload_file read failed");
    return 0;
  }
  close(fd);
  CUresult rc = len ? p_cuMemcpyHtoD(buf_ptr[id64] + (size_t)dst64, tmp, len) : 0;
  free(tmp);
  if (rc) {
    char m[128];
    snprintf(m, sizeof(m), "upload_file copy: %s", cu_err(rc));
    resp_err(m);
    return 0;
  }
  return resp_leaf();
}

static int handle_download(Node *root) {
  Node *r = root;
  Node *a_id, *a_off, *a_len;
  if (take_arg(&r, &a_id) < 0 || take_arg(&r, &a_off) < 0) {
    resp_err("download short");
    return 0;
  }
  a_len = r;
  int64_t id64, off64, len64;
  if (expect_int(a_id, &id64) < 0 || expect_int(a_off, &off64) < 0 ||
      expect_int(a_len, &len64) < 0 || off64 < 0 || len64 < 0) {
    resp_err("download bad arg");
    return 0;
  }
  if (id64 <= 0 || id64 >= MAX_BUFS || !buf_ptr[id64]) {
    resp_err("download bad id");
    return 0;
  }
  if ((size_t)off64 + (size_t)len64 > buf_len[id64] || len64 > 256LL * 1024 * 1024) {
    resp_err("download out of bounds");
    return 0;
  }
  uint32_t len = (uint32_t)len64;
  uint8_t *tmp = len ? (uint8_t *)malloc(len) : NULL;
  if (len && !tmp) {
    resp_err("download oom");
    return 0;
  }
  CUresult rc = len ? p_cuMemcpyDtoH(tmp, buf_ptr[id64] + (size_t)off64, len) : 0;
  if (rc) {
    free(tmp);
    char m[128];
    snprintf(m, sizeof(m), "cuMemcpyDtoH: %s", cu_err(rc));
    resp_err(m);
    return 0;
  }
  int out = resp_bytes(tmp, len);
  free(tmp);
  return out;
}

static int handle_load_ptx(Node *arg) {
  uint8_t *srcp;
  uint32_t len;
  if (expect_bytes(arg, &srcp, &len) < 0) {
    resp_err("ptx bad arg");
    return 0;
  }
  if (init_cuda() < 0) {
    resp_err("cuda init failed");
    return 0;
  }
  char *src = (char *)malloc((size_t)len + 1);
  if (!src) {
    resp_err("ptx oom");
    return 0;
  }
  memcpy(src, srcp, len);
  src[len] = 0;
  int id = 1;
  while (id < MAX_MODS && mods[id])
    id++;
  if (id >= MAX_MODS) {
    free(src);
    resp_err("module table full");
    return 0;
  }
  CUmodule m = NULL;
  CUresult rc = p_cuModuleLoadData(&m, src);
  free(src);
  if (rc) {
    char err[160];
    snprintf(err, sizeof(err), "cuModuleLoadData: %s", cu_err(rc));
    resp_err(err);
    return 0;
  }
  mods[id] = m;
  return resp_int(id);
}

static int parse_u32_pair(Node *n, int64_t *a, int64_t *b) {
  Node *x, *y;
  if (unpack_pair(n, &x, &y) < 0)
    return -1;
  if (expect_int(x, a) < 0 || expect_int(y, b) < 0)
    return -1;
  return 0;
}

static int parse_triple_ints(Node *n, int64_t *a, int64_t *b, int64_t *c) {
  Node *x, *rest, *y, *z;
  if (unpack_pair(n, &x, &rest) < 0)
    return -1;
  if (unpack_pair(rest, &y, &z) < 0)
    return -1;
  if (expect_int(x, a) < 0 || expect_int(y, b) < 0 || expect_int(z, c) < 0)
    return -1;
  return 0;
}

static int handle_launch(Node *root) {
  Node *r = root;
  Node *a_mod, *a_fn, *a_grid, *a_block, *a_smem, *a_args;
  if (take_arg(&r, &a_mod) < 0 || take_arg(&r, &a_fn) < 0 ||
      take_arg(&r, &a_grid) < 0 || take_arg(&r, &a_block) < 0 ||
      take_arg(&r, &a_smem) < 0) {
    async_log("launch short");
    return 0;
  }
  a_args = r;
  int64_t mod64, smem64;
  int64_t gx, gy, gz, bx, by, bz;
  uint8_t *fnp;
  uint32_t fn_len;
  if (expect_int(a_mod, &mod64) < 0 || expect_bytes(a_fn, &fnp, &fn_len) < 0 ||
      parse_triple_ints(a_grid, &gx, &gy, &gz) < 0 ||
      parse_triple_ints(a_block, &bx, &by, &bz) < 0 ||
      expect_int(a_smem, &smem64) < 0) {
    async_log("launch bad arg");
    return 0;
  }
  if (mod64 <= 0 || mod64 >= MAX_MODS || !mods[mod64] || fn_len >= 512) {
    async_log("launch bad module/fn");
    return 0;
  }
  char fn[512];
  memcpy(fn, fnp, fn_len);
  fn[fn_len] = 0;

  CUdeviceptr bufs[32];
  uint32_t scalars[32];
  void *params[32];
  uint32_t nargs = 0;
  Node *cur = a_args;
  while (!node_is_leaf(cur)) {
    Node *head, *tail;
    if (nargs >= 32 || unpack_pair(cur, &head, &tail) < 0) {
      async_log("launch args bad list");
      return 0;
    }
    cur = tail;
    Node *tag, *rest;
    if (unpack_pair(head, &tag, &rest) < 0) {
      async_log("launch arg bad tag");
      return 0;
    }
    Node *val, *nil;
    if (unpack_pair(rest, &val, &nil) < 0 || !node_is_leaf(nil)) {
      async_log("launch arg not unary rose");
      return 0;
    }
    uint8_t *tp;
    uint32_t tlen;
    int64_t iv;
    if (expect_bytes(tag, &tp, &tlen) < 0 || expect_int(val, &iv) < 0) {
      async_log("launch arg bad payload");
      return 0;
    }
    if (tlen == 3 && memcmp(tp, "buf", 3) == 0) {
      if (iv <= 0 || iv >= MAX_BUFS || !buf_ptr[iv]) {
        async_log("launch bad buf arg");
        return 0;
      }
      bufs[nargs] = buf_ptr[iv];
      params[nargs] = &bufs[nargs];
    } else if ((tlen == 3 && memcmp(tp, "i32", 3) == 0) ||
               (tlen == 3 && memcmp(tp, "f32", 3) == 0)) {
      scalars[nargs] = (uint32_t)(uint64_t)iv;
      params[nargs] = &scalars[nargs];
    } else {
      async_log("launch unknown arg kind");
      return 0;
    }
    nargs++;
  }
  if (init_cuda() < 0) {
    async_log("launch cuda init failed");
    return 0;
  }
  CUfunction f = NULL;
  CUresult rc = p_cuModuleGetFunction(&f, mods[mod64], fn);
  if (rc) {
    char err[160];
    snprintf(err, sizeof(err), "cuModuleGetFunction(%s): %s", fn, cu_err(rc));
    async_log(err);
    return 0;
  }
  rc = p_cuLaunchKernel(f, (unsigned)gx, (unsigned)gy, (unsigned)gz,
                        (unsigned)bx, (unsigned)by, (unsigned)bz,
                        (unsigned)smem64, NULL, params, NULL);
  if (rc) {
    char err[160];
    snprintf(err, sizeof(err), "cuLaunchKernel(%s): %s", fn, cu_err(rc));
    async_log(err);
  }
  return 0;
}

static int parse_cfg(Node *n, int64_t *dtype, int64_t *opA, int64_t *opB) {
  Node *x, *rest, *y, *z;
  if (unpack_pair(n, &x, &rest) < 0 || unpack_pair(rest, &y, &z) < 0)
    return -1;
  if (expect_int(x, dtype) < 0 || expect_int(y, opA) < 0 ||
      expect_int(z, opB) < 0)
    return -1;
  return 0;
}

static int parse_desc3(Node *n, int64_t *buf, int64_t *off, int64_t *ld) {
  return parse_triple_ints(n, buf, off, ld);
}

static int parse_cdesc(Node *n, int64_t *buf, int64_t *off, int64_t *ld,
                       int64_t *alpha, int64_t *beta) {
  Node *a, *rest, *b, *c;
  if (unpack_pair(n, &a, &rest) < 0)
    return -1;
  if (unpack_pair(rest, &b, &c) < 0)
    return -1;
  Node *ldn, *ab;
  if (unpack_pair(c, &ldn, &ab) < 0)
    return -1;
  Node *al, *be;
  if (unpack_pair(ab, &al, &be) < 0)
    return -1;
  if (expect_int(a, buf) < 0 || expect_int(b, off) < 0 ||
      expect_int(ldn, ld) < 0 || expect_int(al, alpha) < 0 ||
      expect_int(be, beta) < 0)
    return -1;
  return 0;
}

static int handle_gemm(Node *root) {
  Node *r = root;
  Node *a_cfg, *a_dims, *a_adesc, *a_bdesc, *a_cdesc, *a_batch;
  if (take_arg(&r, &a_cfg) < 0 || take_arg(&r, &a_dims) < 0 ||
      take_arg(&r, &a_adesc) < 0 || take_arg(&r, &a_bdesc) < 0 ||
      take_arg(&r, &a_cdesc) < 0) {
    async_log("gemm short");
    return 0;
  }
  a_batch = r;
  (void)a_batch;
  int64_t dtype, opA, opB;
  int64_t dn, dm, dk;
  int64_t aid, aoff, ald;
  int64_t bid, boff, bld;
  int64_t cid, coff, cld, alpha_bits, beta_bits;
  if (parse_cfg(a_cfg, &dtype, &opA, &opB) < 0 ||
      parse_triple_ints(a_dims, &dn, &dm, &dk) < 0 ||
      parse_desc3(a_adesc, &aid, &aoff, &ald) < 0 ||
      parse_desc3(a_bdesc, &bid, &boff, &bld) < 0 ||
      parse_cdesc(a_cdesc, &cid, &coff, &cld, &alpha_bits, &beta_bits) < 0) {
    async_log("gemm bad arg");
    return 0;
  }
  if (dtype != 0) {
    async_log("gemm only f32 dtype supported");
    return 0;
  }
  if (aid <= 0 || aid >= MAX_BUFS || !buf_ptr[aid] || bid <= 0 ||
      bid >= MAX_BUFS || !buf_ptr[bid] || cid <= 0 || cid >= MAX_BUFS ||
      !buf_ptr[cid]) {
    async_log("gemm bad buffer");
    return 0;
  }
  if (init_cuda() < 0) {
    async_log("gemm cuda init failed");
    return 0;
  }
  uint32_t alpha_u = (uint32_t)(uint64_t)alpha_bits;
  uint32_t beta_u = (uint32_t)(uint64_t)beta_bits;
  float alpha, beta;
  memcpy(&alpha, &alpha_u, 4);
  memcpy(&beta, &beta_u, 4);
  int cublas_opA = (opA == 0) ? 0 : 1;
  int cublas_opB = (opB == 0) ? 0 : 1;
  cublasStatus_t st = p_cublasSgemm(
      cublas, cublas_opA, cublas_opB, (int)dn, (int)dm, (int)dk, &alpha,
      (const float *)(uintptr_t)(buf_ptr[aid] + (size_t)aoff), (int)ald,
      (const float *)(uintptr_t)(buf_ptr[bid] + (size_t)boff), (int)bld, &beta,
      (float *)(uintptr_t)(buf_ptr[cid] + (size_t)coff), (int)cld);
  if (st != 0) {
    char err[128];
    snprintf(err, sizeof(err), "cublasSgemm failed %d", st);
    async_log(err);
  }
  return 0;
}

int main(void) {
  if (getenv("TCVM_GPU_VERBOSE"))
    verbose = 1;
  if (verbose)
    fprintf(stderr, "tcvm-gpu-helper: WT1 persistent mode\n");
  for (;;) {
    uint8_t op;
    if (wt1_read_exact(&op, 1) < 0)
      break;
    Node *arg = parse_node();
    if (!arg) {
      fprintf(stderr, "tcvm-gpu-helper: malformed WT1 tree for op %u\n",
              (unsigned)op);
      return 2;
    }
    if (verbose)
      fprintf(stderr, "tcvm-gpu-helper: op=%u\n", (unsigned)op);
    if (op >= 32 && op <= 39)
      op = (uint8_t)(op - 13);
    if (op == 19) {
      handle_alloc(arg);
    } else if (op == 20) {
      handle_free(arg);
    } else if (op == 21) {
      handle_upload(arg);
    } else if (op == 22) {
      handle_upload_file(arg);
    } else if (op == 23) {
      handle_download(arg);
    } else if (op == 24) {
      handle_load_ptx(arg);
    } else if (op == 25) {
      handle_launch(arg);
    } else if (op == 26) {
      handle_gemm(arg);
    } else {
      fprintf(stderr, "tcvm-gpu-helper: unknown op %u\n", (unsigned)op);
      return 2;
    }
    node_free(arg);
    request_reset();
  }
  return 0;
}
