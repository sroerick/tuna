#!/usr/bin/env python3
"""Deterministic memory-GC emitted-instruction refinement contract checker.

Checks the instruction-list builders in the pure-Tuna x86-64 heap/VM/rim
sources against the kernel-checked model obligations for
memory.gc.root-remapping-complete. This is a structural contract check over
the emitted x86-64 assembly items (labels, offsets, branches, calls, and
instruction order), run by test-memory-proofs.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HEAP = ROOT / "packages/core_tcvm_heap_x64/tcvm_heap_x64.tuna"
VM = ROOT / "packages/core_tcvm_vm_x64/tcvm_vm_x64.tuna"
RIM = ROOT / "packages/core_tcvm_rim_x64/tcvm_rim_x64.tuna"

checks = 0

def norm(text):
    return re.sub(r"\s+", " ", text).strip()

def fail(name, detail):
    print(f"memory refinement check failed ({name}): {detail}", file=sys.stderr)
    raise SystemExit(1)

def load(path):
    text = path.read_text()
    return text

def region(src, start, end, name):
    i = src.find(start)
    if i < 0:
        fail(name, f"missing start marker {start!r}")
    j = src.find(end, i + len(start))
    if j < 0:
        fail(name, f"missing end marker {end!r}")
    return norm(src[i:j])

def ordered(name, text, patterns):
    global checks
    pos = 0
    for pat in patterns:
        p = norm(pat)
        idx = text.find(p, pos)
        if idx < 0:
            fail(name, f"missing or out-of-order instruction contract: {pat}")
        pos = idx + len(p)
        checks += 1

def absent(name, text, patterns):
    global checks
    for pat in patterns:
        if norm(pat) in text:
            fail(name, f"unexpected instruction/field in refinement region: {pat}")
        checks += 1

heap = load(HEAP)
vm = load(VM)
rim = load(RIM)

# 1. _gc_remap_one boundary/forwarding/tag dispatch contract.
remap_one = region(heap, 'x_label "_gc_remap_one";', 'x_label "_vm_compact_bfs";', "gc-remap-one")
ordered("gc-remap-one", remap_one, [
    'x_label "_gc_remap_one";',
    'x_load_disp rcx rbp 16;',
    'x_cmp_rr rdi rcx; x_jl "_gro_ret_same";',
    'x_load_disp rcx rbp 8;',
    'x_cmp_rr rdi rcx; x_jge "_gro_ret_same";',
    'x_load_disp r9 rbp 0;',
    'x_load_sib8 r10 r9 rdi;',
    'x_test_ri r10 3; x_jz "_gro_forwarded";',
    'x_load_disp r11 rbp 32;',
    'x_mov_rr rax r11; x_add_ri rax 1;',
    'x_store_disp rbp 32 rax;',
    'x_mov_rr rax r11; x_shl_ri rax 2; x_store_sib8 r9 rdi rax;',
    'x_mov_rr rcx r10; x_and_ri rcx 3;',
    'x_cmp_ri rcx tag_ext;',
    'x_jnz "_gro_plain";',
    'x_label "_gro_int";',
    'x_label "_gro_bytes";',
    'x_label "_gro_plain";',
    'x_label "_gro_forwarded";',
    'x_mov_rr rax r10; x_shr_ri rax 2; x_ret;',
    'x_label "_gro_ret_same";',
    'x_mov_rr rax rdi;',
])
absent("gc-remap-one-meta", remap_one, [
    "vm_off_pending_op", "vm_off_err_ptr", "vm_off_err_len",
    "vm_off_hprim_", "vm_off_watch", "vm_off_fuel",
    "vm_off_status", "vm_off_steps", "vm_off_dirty",
])

# 2. _gc_roots root enumeration, stack tag packing, extras, BFS scan, install.
gc_roots = region(heap, 'x_label "_gc_roots";', 'x_label "_gc_installed";', "gc-roots")
ordered("gc-roots", gc_roots, [
    'x_load_disp rdi r15 vm_off_reg_f; x_call "_gc_remap_one"; x_store_disp r15 vm_off_reg_f rax;',
    'x_load_disp rdi r15 vm_off_reg_x; x_call "_gc_remap_one"; x_store_disp r15 vm_off_reg_x rax;',
    'x_load_disp rdi r15 vm_off_reg_deliver; x_call "_gc_remap_one"; x_store_disp r15 vm_off_reg_deliver rax;',
    'x_load_disp rdi r15 vm_off_pending_arg; x_call "_gc_remap_one"; x_store_disp r15 vm_off_pending_arg rax;',
    'x_load_disp rdi r15 vm_off_res_h; x_call "_gc_remap_one"; x_store_disp r15 vm_off_res_h rax;',
    'x_load_disp r13 r15 vm_off_sp;',
    'x_label "_gc_stk_loop";',
    'x_load_disp r8 r15 vm_off_stack;',
    'x_mov_rr rdi r14; x_shr_ri rdi 2; x_and_ri rdi mask30;',
    'x_call "_gc_remap_one";',
    'x_cmp_ri rcx k_stem_first;',
    'x_mov_rr rdi r14; x_shr_ri rdi 32;',
    'x_call "_gc_remap_one";',
    'x_shl_ri rax 2; x_shl_ri rdx 32;',
    'x_or_rr rax rdx; x_or_ri rax k_stem_first;',
    'x_label "_gc_stk_store";',
    'x_label "_gc_stk_done";',
    'x_load_disp r13 r15 vm_off_extra_cnt;',
    'x_label "_gc_ext_loop";',
    'x_load_disp r8 r15 vm_off_extra_ptrs;',
    'x_call "_gc_remap_one";',
    'x_label "_gc_ext_done";',
    'x_label "_gc_bfs";',
    'x_cmp_ri rcx tag_stem;',
    'x_cmp_ri rcx tag_fork;',
    'x_label "_gc_bfs_chk_jet";',
    'x_call "_gc_remap_one";',
    'x_shl_ri rax 32;',
    'x_label "_gc_bfs_done";',
    'x_load_disp rax rbp 24; x_store_disp r15 vm_off_nodes rax;',
    'x_load_disp r12 rbp 32; x_store_disp r15 vm_off_top r12;',
    'x_load_disp rax rbp 40; x_store_disp r15 vm_off_ints rax;',
    'x_load_disp rax rbp 48; x_store_disp r15 vm_off_int_top rax;',
    'x_load_disp rax rbp 56; x_store_disp r15 vm_off_b_off rax;',
    'x_load_disp rax rbp 64; x_store_disp r15 vm_off_b_len rax;',
    'x_load_disp rax rbp 72; x_store_disp r15 vm_off_b_desc_top rax;',
    'x_load_disp rax rbp 80; x_store_disp r15 vm_off_b_buf rax;',
    'x_load_disp rax rbp 88; x_store_disp r15 vm_off_b_buf_top rax;',
])
absent("gc-roots-nonhandle", gc_roots, [
    "vm_off_pending_op", "vm_off_err_ptr", "vm_off_err_len",
    "vm_off_hprim_", "vm_off_watch", "vm_off_fuel",
    "vm_off_status", "vm_off_steps", "vm_off_dirty",
])

# 3. Side-arena buffer growth, subslice bounds, lazy bit/materialization.
ensure_buf = region(heap, 'x_label "_vm_ensure_b_buf";', 'x_label "_vm_grow_stack";', "ensure-b-buf")
ordered("ensure-b-buf", ensure_buf, [
    'x_load_disp rax r15 vm_off_b_buf_top;',
    'x_add_rr rax rdi;',
    'x_load_disp rcx r15 vm_off_b_buf_cap;',
    'x_cmp_rr rax rcx;',
    'x_jle "_ebb_ok";',
    'x_label "_ebb_grow_loop";',
    'x_shl_ri r13 1;',
    'x_cmp_rr r13 rax;',
    'x_jl "_ebb_grow_loop";',
    'x_call "_mmap_anon";',
    'x_call "_memcpy_bytes";',
    'x_store_disp r15 vm_off_b_buf rbx;',
    'x_store_disp r15 vm_off_b_buf_cap r13;',
    'x_label "_ebb_ok";',
])
subslice = region(heap, 'x_label "_vm_alloc_bytes_subslice";', 'x_label "_vm_alloc_bytes_concat";', "bytes-subslice")
ordered("bytes-subslice", subslice, [
    'x_load_disp r8 r15 vm_off_b_off;',
    'x_load_disp r9 r15 vm_off_b_len;',
    'x_load_sib8 r10 r8 rdi;',
    'x_load_sib8 r11 r9 rdi;',
    'x_cmp_ri rsi 0; x_jge "_ss_s0"; x_mov_imm64 rsi 0; x_label "_ss_s0";',
    'x_cmp_rr rsi r11; x_jle "_ss_s1"; x_mov_rr rsi r11; x_label "_ss_s1";',
    'x_mov_rr rcx r11; x_sub_rr rcx rsi;',
    'x_cmp_ri rdx 0; x_jge "_ss_l0"; x_mov_imm64 rdx 0; x_label "_ss_l0";',
    'x_cmp_rr rdx rcx; x_jle "_ss_l1"; x_mov_rr rdx rcx; x_label "_ss_l1";',
    'x_mov_rr rdi r10; x_add_rr rdi rsi;',
    'x_mov_rr rsi rdx;',
    'x_jmp "_vm_alloc_bytes_desc";',
])
encode_bits = region(heap, 'x_label "_vm_encode_uint64_bits";', 'x_label "_vm_materialize_one";', "encode-bits")
ordered("encode-bits", encode_bits, [
    'x_label "_vm_encode_uint64_bits";',
    'x_test_rr rdi rdi;',
    'x_jnz "_eub_nz";',
    'x_label "_eub_nz";',
    'x_label "_eub_push";',
    'x_and_ri rdx 1;',
    'x_shr_ri rax 1;',
    'x_label "_eub_build";',
    'x_label "_eub_pop";',
    'x_call "_vm_alloc_fork";',
    'x_label "_eub_done";',
])
materialize = region(heap, 'x_label "_vm_materialize_one";', 'x_label "_vm_unpack_pair";', "materialize-one")
ordered("materialize-one", materialize, [
    'x_label "_vm_materialize_one";',
    'x_cmp_ri rcx tag_ext;',
    'x_jz "_mo_ext";',
    'x_label "_mo_ext";',
    'x_cmp_ri rcx ext_prim; x_jz "_mo_prim";',
    'x_cmp_ri rcx ext_int;  x_jz "_mo_int";',
    'x_cmp_ri rcx ext_bytes; x_jz "_mo_bytes";',
    'x_cmp_ri rcx ext_jet;  x_jz "_mo_jet";',
    'x_label "_mo_jet";',
    'x_shr_ri rax 27;',
    'x_label "_mo_prim";',
    'x_call "_vm_alloc_bytes_copy";',
    'x_label "_mo_int";',
    'x_shl_ri rdi 1;',
    'x_sar_ri rdx 63;',
    'x_xor_rr rdi rdx;',
    'x_label "_mo_bytes";',
    'x_load_u8_sib1 rdi r8 r12;',
    'x_call "_vm_encode_uint64_bits";',
    'x_label "_mob_rest";',
    'x_call "_vm_alloc_bytes_desc";',
])
# Copy path preserves jet node and remaps canonical high handle during BFS.
cp = region(heap, 'x_label "_cp_shallow";', 'x_label "_vm_copy_tree";', "copy-shallow")
ordered("copy-shallow", cp, [
    'x_cmp_ri r10 ext_int; x_jz "_cps_int";',
    'x_cmp_ri r10 ext_bytes; x_jz "_cps_bytes";',
    'x_cmp_ri r10 ext_jet; x_jz "_cps_jet";',
    'x_label "_cps_jet";',
    'x_load_disp rax r15 vm_off_no_jets;',
    'x_label "_cps_jet_strip";',
    'x_shr_ri r9 27;',
    'x_call "_cp_shallow";',
])
ct = region(heap, 'x_label "_ct_bfs";', 'x_label "_ct_done";', "copy-bfs")
ordered("copy-bfs", ct, [
    'x_label "_ct_bfs";',
    'x_label "_ct_fork";',
    'x_label "_ct_chk_jet";',
    'x_cmp_ri rcx ext_jet;',
    'x_mov_rr rsi r13; x_shr_ri rsi 32;',
    'x_call "_cp_shallow";',
    'x_shl_ri rax 32;',
])

# 4. Host/actor root-mirroring and non-handle metadata contract.
spawn = region(rim, 'x_label "_beam_spawn";', 'x_label "_beam_crash_actor";', "beam-spawn")
ordered("beam-spawn", spawn, [
    'x_label "_beam_spawn";',
    'x_call "_vm_create";',
    'x_mov_rr rax r9; x_add_ri rax act_off_mbox;',
    'x_store_disp r8 vm_off_extra_ptrs rax;',
    'x_mov_imm64 rax 64; x_store_disp r8 vm_off_extra_cnt rax;',
    'x_call "_vm_copy_tree";',
    'x_store_disp r9 act_off_prog rax;',
    'x_call "_vm_copy_tree";',
    'x_store_disp r9 act_off_arg rax;',
    'x_call "_beam_rq_push";',
])
step = region(rim, 'x_label "_beam_step_actor";', 'x_label "_beam_run_all";', "beam-step-actor")
ordered("beam-step-actor", step, [
    'x_label "_beam_step_actor";',
    'x_load_disp rax r12 act_off_start;',
    'x_test_rr rax rax; x_jnz "_bsa_cont";',
    'x_mov_imm64 rax 1; x_store_disp r12 act_off_start rax;',
    'x_load_disp rsi r12 act_off_prog;',
    'x_load_disp rdx r12 act_off_arg;',
    'x_call "_vm_start";',
    'x_label "_bsa_cont";',
    'x_call "_vm_continue";',
    'x_label "_bsa_status";',
    'x_cmp_ri rax status_normal; x_jnz "_bsa_not_norm";',
    'x_mov_imm64 rax act_done; x_store_disp r12 act_off_state rax;',
    'x_load_disp rdx r15 vm_off_res_h; x_store_disp r12 act_off_res rdx;',
    'x_load_disp rdi r15 vm_off_pending_arg; x_call "_vm_unpack_pair";',
    'x_call "_vm_copy_tree";',
    'x_mov_rr r10 rdx; x_add_ri r10 act_off_mbox;',
    'x_store_sib8 r10 r9 rax;',
    'x_load_disp r9 r12 act_off_mhead;',
    'x_mov_rr r10 r12; x_add_ri r10 act_off_mbox;',
    'x_load_sib8 rsi r10 r9;',
])
# The actor extra-roots mirror is mailbox-only; stored actor fields are
# consumed once by _vm_start before any GC-collecting VM step, and results
# are published only at terminal status_normal. Ensure metadata fields never
# enter the GC remap root loops in the heap file.
absent("heap-gc-root-remap-nonhandle", remap_one + " " + gc_roots, [
    "vm_off_pending_op", "vm_off_err_ptr", "vm_off_err_len",
    "vm_off_hprim_top", "vm_off_hprim_cap", "vm_off_hprim_buf",
    "vm_off_watch", "vm_off_fuel",
])

print(f"memory refinement checks passed (checks={checks})")
