# core/gpu

Pure-Tuna GPU host library (`caps [gpu]`): VRAM allocation, upload/download,
PTX module loading, kernel launch, and cuBLAS GEMM. `tcvm_gpu_helper.c` is the
out-of-process CUDA driver/cuBLAS helper spawned by the x86-64 rim.

## Runtime helper

Build the helper with:

```sh
gcc -O2 -o tcvm-gpu-helper packages/core_gpu/tcvm_gpu_helper.c -ldl -lm
```

The rim looks for `TCVM_GPU_HELPER=/path/to/helper`, falling back to
`./tcvm-gpu-helper`. The helper is persistent per rim: the host writes WT1
encoded requests to its stdin and reads WT1 responses from stdout (launch and
gemm are fire-and-forget pipelined ops).

WT1 request: `[u8 op_id][WT1 tree]`; op ids 32..39 are
`alloc, free, upload, upload_file, download, load_ptx, launch, gemm`.
Sync responses are `[status: u8][kind: u8][u32 len][payload]` where kind 0 is
leaf, 1 is an 8-byte signed int, and 2 is bytes. The helper decodes both
decoded `ext_int`/`ext_bytes` nodes and Tuna's canonical zigzag bit-list
integer / byte-tree encodings.

## Bootstrap note

`core/compiler-package` registers `gpu.*` in `pack_prims` using
`host_prim_marker`, which builds the canonical
`Fork(cprim_gate, Fork(encoded_name, Leaf))` tree with ordinary Tuna trees.
That lets a seed compiler without `gpu.*` compile the new compiler package;
TPK3 decode recognizes the marker as `ext_prim`, and the capability scanner
recovers the primitive name from it.

GPU capability bits are allocated above the fs bits (32..39), with a 64-bit
`cap_mask_all` so both `fs` (19..31) and `gpu` (32..39) fit.
