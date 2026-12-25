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
CERT = ROOT / "packages/core_memory_cert/cert.tuna"
AOT = ROOT / "packages/core_aot_x64/aot_x64.tuna"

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

cert_src = load(CERT)
aot_src = load(AOT)

# 5. Proof-carrying memory certificate checker (Roadmap Step 4): the trusted
# verifier must replay constructor/pattern/escape obligations, bind witnesses,
# reject malformed/unknown/duplicate obligations, and return #gc on every
# failure path. AOT must emit and verify a certificate before region emission.
direct_check = region(cert_src, 'export def mc_verify_direct val pat cert =',
                      'export def mc_verify_named name val body cert =',
                      "cert-direct-check")
ordered("cert-direct-check", direct_check, [
    'match cert with',
    '<"memcert" | <"direct" |>, #region, <"claims" | ne, bd>, obs> ->',
    'if ne == true && bd == true',
    '&& mc_site_is_region val pat',
    '&& mc_direct_obs_shape_ok obs',
    '&& mc_require_obl "constructor-tree" (mc_tree_witness val) obs',
    '&& mc_require_obl "consumes-tree" (mc_consume_witness val pat) obs',
    '&& mc_require_obl "pure-pattern" (mc_pure_witness pat) obs',
    '&& mc_require_obl "region-window" (mc_window_witness val) obs',
    'then #region',
    'else #gc',
    '<"memcert" | _, #gc, _, _> -> #gc',
    '_ -> #gc',
])
named_check = region(cert_src, 'export def mc_verify_named_helpers helpers name val body cert =',
                     'export def mc_verify_named name val body cert =',
                     "cert-named-check")
ordered("cert-named-check", named_check, [
    'match cert with',
    '<"memcert" | <"named" |>, #region, <"claims" | ne, bd>, obs> ->',
    'if ne == true && bd == true',
    '&& mc_named_let_region_ok_helpers helpers name val body',
    '&& mc_named_obs_shape_ok obs',
    '&& mc_require_obl "constructor-tree" (mc_tree_witness val) obs',
    '&& mc_require_obl "body-match" (mc_body_match_witness name body) obs',
    '&& mc_require_obl "arms-consume-tree"',
    '&& mc_require_obl "branch-flow"',
    '&& mc_require_obl "intervening-lets"',
    '&& mc_require_obl "no-escape" (mc_escape_witness name body) obs',
    '&& mc_require_obl "region-window" (mc_window_witness val) obs',
    'then #region',
    'else #gc',
    '<"memcert" | _, #gc, _, _> -> #gc',
    '_ -> #gc',
])
emit_named = region(cert_src, 'export def mc_emit_named_cert_helpers helpers name val body =',
                    'export def mc_emit_named_cert name val body =',
                    "cert-emit-named")
ordered("cert-emit-named", emit_named, [
    'if mc_named_let_region_ok_helpers helpers name val body then',
    '<"memcert" | <"named" |>, #region,',
    '<"claims" | true, true>, mc_named_obligations_h helpers name val body>',
    'else',
    'mc_named_reject_reason helpers name val body>',
])
# AOT must verify before region emission and retain the GC baseline else path.
aot_named = region(aot_src,
                   '-- Roadmap Steps 4-5: proof-carrying certificate checked by the trusted',
                   '| <"e_let" | name, is_rec, params, val, body> ->',
                   "aot-cert-named-wiring")
ordered("aot-cert-named-wiring", aot_named, [
    'let strat = mem_scalar_strategy_named ctx env lfns name val body in',
    'if strat == #scalar then',
    'emit_scalar_named emit_expr ctx env lfns next_slot fb_lbl name val body is_tail acc lid',
    'else if strat == #region then',
    'emit_region_named emit_expr ctx env lfns next_slot fb_lbl name val body is_tail acc lid',
    'else',
    'let <a1, l1, tv> = emit_expr ctx env lfns next_slot false val acc lid in',
    'emit_expr ctx (map_put name (<next_slot, tv>) env) lfns (next_slot + 1) is_tail body a2 l1',
])
aot_direct = region(aot_src,
                    '-- Roadmap Steps 4-5: #scalar eliminates even temporary region node',
                    '| <"e_match" | <"e_leaf" |>, arms> ->',
                    "aot-cert-direct-wiring")
ordered("aot-cert-direct-wiring", aot_direct, [
    'let strat = mem_scalar_strategy_direct val pat in',
    'if strat == #scalar then',
    'emit_scalar_direct emit_expr ctx env lfns next_slot fb_lbl val pat body is_tail acc lid',
    'else if strat == #region then',
    'emit_region_ctor emit_expr ctx env lfns next_slot fb_lbl val scrut_slot base_slot acc lid',
    'region_rollback_code base_slot a3',
    'else',
    'let <a1, l1, tv> = emit_expr ctx env lfns next_slot false val acc lid in',
    'emit_expr ctx env2 lfns ns2 is_tail body a3 l2',
])

# 6. Scalar-replacement / unboxed immediate-leaf fast path (Roadmap Step 5):
# certificate checker checks scalar obligations and returns #gc on any failure;
# scalar emitters write leaf values directly to frame slots with no heap/region
# allocation calls, no temporary node stores, and no rollback.
scalar_direct_check = region(cert_src, 'export def mc_verify_direct_scalar val pat cert =',
                             'export def mc_verify_named_scalar name val body cert =',
                             "cert-scalar-direct-check")
ordered("cert-scalar-direct-check", scalar_direct_check, [
    'match cert with',
    '<"memcert" | <"scalar-direct" |>, #scalar, <"claims" | ne, bd>, obs> ->',
    'if ne == true && bd == true',
    '&& mc_scalar_direct_ok val pat',
    '&& mc_scalar_direct_obs_shape_ok obs',
    '&& mc_require_obl "constructor-tree" (mc_scalar_tree_witness val) obs',
    '&& mc_require_obl "region-window" (mc_scalar_window_witness val) obs',
    '&& mc_require_obl "scalar-pattern" (mc_scalar_pat_witness pat) obs',
    '&& mc_require_obl "leaf-plan" (mc_leaf_plan_witness val) obs',
    '&& mc_require_obl "int-leaf-plan" (mc_int_leaf_plan_witness val) obs',
    'then #scalar',
    'else #gc',
    '_ -> #gc',
])
scalar_named_check = region(cert_src, 'export def mc_verify_named_scalar_helpers helpers name val body cert =',
                            'export def mc_verify_named_scalar name val body cert =',
                            "cert-scalar-named-check")
ordered("cert-scalar-named-check", scalar_named_check, [
    'match cert with',
    '<"memcert" | <"scalar-named" |>, #scalar, <"claims" | ne, bd>, obs> ->',
    'if ne == true && bd == true',
    '&& mc_named_scalar_ok_helpers helpers name val body',
    '&& mc_scalar_named_obs_shape_ok obs',
    '&& mc_require_obl "constructor-tree" (mc_scalar_tree_witness val) obs',
    '&& mc_require_obl "region-window" (mc_scalar_window_witness val) obs',
    '&& mc_require_obl "scalar-pattern"',
    '&& mc_require_obl "leaf-plan" (mc_leaf_plan_witness val) obs',
    '&& mc_require_obl "int-leaf-plan" (mc_int_leaf_plan_witness val) obs',
    '&& mc_require_obl "body-match" (mc_body_match_witness name body) obs',
    '&& mc_require_obl "scalar-body" (mc_scalar_body_witness name body) obs',
    '&& mc_require_obl "scalar-guards"',
    '&& mc_require_obl "branch-flow"',
    '&& mc_require_obl "intervening-lets"',
    '&& mc_require_obl "no-escape" (mc_escape_witness name body) obs',
    'then #scalar',
    'else #gc',
    '_ -> #gc',
])
cert_pure = region(cert_src, 'export def rec mc_callee_expr_pure allowed expr =',
                   'export def rec mc_scalar_guard_ok expr =',
                   "cert-callee-pure")
ordered("cert-callee-pure", cert_pure, [
    'export def rec mc_callee_expr_pure allowed expr =',
    '| <"e_let" | bname, false, [], rhs, body> ->',
    'mc_callee_expr_pure allowed rhs',
    '&& mc_callee_expr_pure (bname :: allowed) body',
    '| <"e_match" | scrut, arms> ->',
    'if not (mc_callee_expr_pure allowed scrut) then false',
    'else if list_len arms == 0 then false',
    'let allowed2 = list_concat [mc_pat_var_names pat; allowed] in',
    'mc_callee_expr_pure allowed2 body',
    '| _ -> false',
])
cert_guard = region(cert_src, 'export def rec mc_scalar_guard_ok expr =',
                    'export def mc_guard_option_scalar_ok guard =',
                    "cert-scalar-guard")
ordered("cert-scalar-guard", cert_guard, [
    '| <"e_num" | _> -> true',
    '| <"e_bool" | _> -> true',
    '| <"e_var" | _> -> true',
    '| <"e_binop" | op, a, b> ->',
    '&& mc_scalar_guard_ok a && mc_scalar_guard_ok b',
    '| <"e_let" | _, false, [], rhs, body> ->',
    'mc_scalar_guard_ok rhs && mc_scalar_guard_ok body',
    '| <"e_match" | scrut, arms> ->',
    'if not (mc_scalar_guard_ok scrut) then false',
    'else if list_len arms == 0 then false',
    '| <"p_wild" |> -> true',
    '| <"p_var" | _> -> true',
    '| <"p_bool" | _> -> true',
    '| <"p_num" | _> -> true',
    '| <"p_leaf" |> -> true',
    '| _ -> false',
])
scalar_select = region(aot_src, 'def mem_scalar_strategy_direct val pat =',
                       'def rec scalar_drop_types n xs =',
                       "aot-scalar-select")
ordered("aot-scalar-select", scalar_select, [
    'match mc_emit_direct_scalar_cert val pat with',
    '<"memcert-not-applicable" | _> ->',
    'mc_verify_direct val pat (mc_emit_direct_cert val pat)',
    'if mc_verify_direct_scalar val pat scert == #scalar then #scalar else #gc',
    'def rec plan_calls_shadowed env lfns plan =',
    'if plan_calls_shadowed env lfns plan then #gc',
    'match mc_emit_named_scalar_cert_helpers helpers name val body with',
    '<"memcert-not-applicable" | _> ->',
    'mc_verify_named_helpers helpers name val body',
    'if mc_verify_named_scalar_helpers helpers name val body scert == #scalar then #scalar else #gc',
])
scalar_bind = region(aot_src, 'def rec scalar_bind_tree fb_lbl val pat slot types env acc lid =',
                     'def rec emit_scalar_leaves', "aot-scalar-bind")
ordered("aot-scalar-bind", scalar_bind, [
    '| <"p_fork" | pa, pb> ->',
    'scalar_bind_tree fb_lbl a pa slot types env acc lid',
    'scalar_bind_tree fb_lbl b pb s1 t1 e1 a1 l1',
    '| <"p_list" | ps> ->',
    'scalar_bind_tree fb_lbl a h slot types env acc lid',
    'scalar_bind_tree fb_lbl b (<"p_list" | t>)',
    '| <"p_var" | name> ->',
    'let ty = scalar_head_type types in',
    'let rest = scalar_drop_types 1 types in',
    'let env2 = map_put name (<slot, ty>) env in',
    '<env2, slot + 1, rest, acc, lid>',
    '| <"p_num" | _> | <"p_bool" | _> | <"p_leaf" |> ->',
    'let <a1, l1> = scalar_leaf_check fb_lbl pat slot ty acc lid in',
])
absent("aot-scalar-bind-no-alloc", scalar_bind, [
    "_vm_alloc", "emit_region_ctor", "vm_off_top", "region_rollback",
])
scalar_emit = region(aot_src, 'def rec emit_scalar_leaves',
                     'def rec emit_region_plan', "aot-scalar-emit")
ordered("aot-scalar-emit", scalar_emit, [
    'let <a1, l1, ty> = emit_e ctx env lfns eval_slot false leaf acc l in',
    'let a2 = x_store_disp rbp (slot_disp (leaf_base + idx)) rax :: a1 in',
    'let lc = scalar_leaf_count val in',
    'let <env2, _, _, a2, l2> = scalar_bind_tree fb_lbl val pat next_slot types env a0 l1',
    'emit_e ctx env2 lfns after is_tail body a2 l2',
    'def rec emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail plan acc lid =',
    '| <"lets" | lets, next> ->',
    'emit_scalar_plan emit_e ctx env2 lfns leaf_base types slot2 fb_lbl val target_ty is_tail next a1 l1',
    '| <"match" | match_body> ->',
    'scalar_bind_tree next_lbl val pat leaf_base types env a (l + 1)',
    'emit_e ctx env2 lfns next_slot is_tail arm_body a_grd l2',
    '| <"branch" | cond, tp, ep> ->',
    'emit_coerce tc #bool fb_lbl a_cond',
    'rev_prepend [x_test_rr rax rax; x_jz else_lbl] a_bool',
    'emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail tp a_test (l1 + 2)',
    'let a_then_j = x_jmp join_lbl :: a_then in',
    'emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail ep a_else_start l_then',
    '| <"switch" | scrut, arms> ->',
    'let <a_s, l_s, ts> = emit_e ctx env lfns next_slot false scrut acc lid in',
    'emit_pat lit_tbl fb_lbl pat scrut_slot ts env (scrut_slot + 1) next_lbl a (l + 1)',
    'plan_guard_code emit_e ctx env2 lfns ns2 next_lbl guard a_pat l1',
    'emit_scalar_plan emit_e ctx env2 lfns leaf_base types ns2 fb_lbl val target_ty is_tail bp a_grd l2',
    'let irref = plan_arm_irrefutable pat guard in',
    'go arms a_store (l_s + 2)',
    '| <"inert" | expr> ->',
    'let a1c = emit_coerce te target_ty fb_lbl a1 in',
    'let plan = named_block_plan name body in',
    'emit_scalar_plan emit_e ctx env lfns next_slot types lets_start fb_lbl val target_ty is_tail plan a0 l0',
])
absent("aot-scalar-emit-no-alloc", scalar_emit, [
    "_vm_alloc", "_aot_alloc", "emit_region_ctor", "emit_region_build",
    "vm_off_top", "region_rollback_code",
])

# 6b. Flat scalar-pure helper inlining plus bounded 2-hop pure helper chains
# (arity 1..3, scalar-pure guards, callseq and nested-loop sites).
# Certificate predicate requires scalar-compatible outer/inner helpers,
# scalar-compatible patterns, pure inline expressions, extras-safe arguments,
# and plan-bound shadow checks; >2-hop/shape-incompatible chains stay on the
# certified region fallback and unsafe/tampered cases fall back to GC.
cert_scalar_helper = region(
    cert_src,
    'export def rec mc_callee_expr_scalar_inline_ok pvars extras forbidden budget expr =',
    '-- ── Tail-recursive loop region-reset certificate analysis',
    "cert-scalar-helper")
ordered("cert-scalar-helper", cert_scalar_helper, [
    'export def rec mc_callee_expr_scalar_inline_ok pvars extras forbidden budget expr =',
    '| <"e_var" | v> -> mc_name_in v pvars || mc_name_in v extras',
    '| <"e_binop" | op, a, b> ->',
    'mc_callee_op_pure op',
    '| <"e_let" | bname, false, [], rhs, body> ->',
    'budget > 0',
    '&& not (mc_name_in bname pvars)',
    '&& not (mc_name_in bname extras)',
    '&& not (mc_name_in bname forbidden)',
    '&& mc_callee_expr_scalar_inline_ok pvars extras forbidden budget rhs',
    '&& mc_callee_expr_scalar_inline_ok (bname :: pvars) extras forbidden (budget - 1) body',
    '| <"e_match" | scrut, arms> ->',
    'if budget <= 0 then false',
    'else if not (mc_callee_expr_scalar_inline_ok pvars extras forbidden budget scrut) then false',
    'else if list_len arms == 0 then false',
    '| <"p_var" | v> ->',
    'not (mc_name_in v pvars)',
    '&& not (mc_name_in v extras)',
    '&& not (mc_name_in v forbidden)',
    'let extra_slot =',
    'match pat with | <"p_var" | _> -> 1 | _ -> 0',
    'let rem = budget - 1 - extra_slot in',
    'mc_callee_expr_scalar_inline_ok',
    'pvars2 extras forbidden rem g',
    'pvars2 extras forbidden rem body',
    'def rec mc_plan_scalar_ok helpers name val shadows plan =',
    'let forbidden = name :: shadows in',
    'let inner_body_scalar_ok iparams ibody =',
    '| <"e_match" | <"e_var" | iv>, iarms> ->',
    'if iv != iparam || list_len iarms == 0 then false',
    '| <"arm" | ipat, iguard, iabody> :: rest ->',
    'let gok =',
    'mc_callee_expr_scalar_inline_ok',
    '(mc_pat_var_names ipat) iextras forbidden 4 g',
    'gok',
    '&& mc_pat_scalar_safe ipat',
    '&& mc_scalar_shape_ok val ipat',
    '&& mc_callee_expr_scalar_inline_ok',
    '(mc_pat_var_names ipat) iextras forbidden 4 iabody',
    'let arm_scalar_ok fname params pextras pat guard abody =',
    'let gok =',
    'mc_callee_expr_scalar_inline_ok',
    '(mc_pat_var_names pat) pextras forbidden 4 g',
    'if not gok then false',
    'else if not (mc_pat_scalar_safe pat) then false',
    'else if not (mc_scalar_shape_ok val pat) then false',
    'else if mc_callee_arm_ok_params fname params pat guard abody then',
    'mc_callee_expr_scalar_inline_ok',
    '(mc_pat_var_names pat) pextras forbidden 4 abody',
    'else',
    'match mc_chain_arm_target helpers fname params pat guard abody with',
    '| <"ok" | _inner, iparams, ibody> ->',
    'inner_body_scalar_ok iparams ibody',
    'let rec call_ok fname extras =',
    'if fname == name || not (mc_scalar_val_expr val) then false',
    'else if list_len extras > 2 then false',
    'else if not (mc_call_extras_ok name fname extras) then false',
    'match mc_find_helper helpers fname with',
    'list_len params == list_len extras + 1',
    '&& mc_helper_params_ok fname params',
    '| param :: pextras ->',
    '| <"e_match" | <"e_var" | v>, arms> ->',
    'arm_scalar_ok fname params pextras pat guard abody',
    '| <"call" | fname, extras> ->',
    'not (mc_name_in fname shadows)',
    '&& call_ok fname extras',
    '| <"callseq" | fname, extras, bname, rest> ->',
    'not (mc_name_in fname shadows)',
    '&& bname != name',
    '&& not (mc_expr_refs_name name rest)',
    '&& not (mc_expr_binds_name name rest)',
    '&& call_ok fname extras',
    'export def mc_named_scalar_ok_helpers helpers name val body =',
    'mc_plan_scalar_ok helpers name val',
    '(mc_plan_bound_names plan) plan',
])
absent("cert-scalar-helper-no-region-cert", cert_scalar_helper, [
    "mc_callee_body_ok_helpers", "mc_plan_call_region_ok",
])
aot_scalar_helper = region(
    aot_src,
    'def emit_scalar_helper_extras emit_e ctx env0 lfns base extras pnames acc lid =',
    'def rec emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail plan acc lid =',
    "aot-scalar-helper-inline")
ordered("aot-scalar-helper-inline", aot_scalar_helper, [
    'def emit_scalar_helper_extras emit_e ctx env0 lfns base extras pnames acc lid =',
    'let <a1, l1, ty> = emit_e ctx env0 lfns slot false e a l in',
    'let a2 = x_store_disp rbp (slot_disp slot) rax :: a1 in',
    'go erest prest (slot + 1) (map_put p (<slot, ty>) env_body) a2 l1',
    'def scalar_helper_arm_lbl prefix n = prefix ++ int_to_bytes n',
    'def emit_scalar_helper_body emit_e ctx env_extra lfns leaf_base types next_slot fb_lbl val params body acc lid target_ty =',
    '| <"e_match" | <"e_var" | v>, arms> ->',
    'if v != param || list_len arms == 0 then',
    'let end_lbl = scalar_helper_arm_lbl lbl_prefix (lid + 1) in',
    'let next_lbl = scalar_helper_arm_lbl lbl_prefix l in',
    'scalar_bind_tree next_lbl val pat leaf_base types env_extra a (l + 1)',
    'plan_guard_code emit_e ctx env2 lfns next_slot next_lbl guard a_bind l1',
    'emit_e ctx env2 lfns next_slot false arm_body a_grd l2',
    'let a_bodyc = emit_coerce tb target_ty fb_lbl a_body in',
    'let irref = plan_arm_irrefutable pat guard in',
    'go arms acc (lid + 2)',
    'def emit_scalar_chain_target emit_e ctx env2 lfns leaf_base types next_slot fb_lbl val inner iargs acc lid target_ty =',
    'match find_aot_helper (named_helpers consts) inner with',
    'match kv_get inner sigs with',
    'emit_scalar_helper_extras emit_e ctx env2 lfns next_slot iargs ipextras acc lid',
    'emit_scalar_helper_body emit_e ctx env_in lfns leaf_base types slot_in fb_lbl val iparams ibody a_ext l_ext rty',
    'def scalar_chain_lbl_prefix cur_id =',
    'def emit_scalar_chain_branch_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty =',
    'emit_scalar_chain_target emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val inner iargs a_grd l3 target_ty',
    'def emit_scalar_chain_branch emit_e args =',
    'let end_lbl = scalar_helper_arm_lbl lbl_prefix (l1 + 1) in',
    'emit_pat lit_tbl fb_lbl pat scrut_slot ts env2 (next_slot + 1) next_lbl a (l + 1)',
    'emit_scalar_chain_branch_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty',
    'def emit_scalar_chain_arm emit_e args =',
    'match collect_app arm_body with',
    'if v != outer_param then',
    'emit_scalar_chain_target emit_e ctx env2 lfns leaf_base types next_slot fb_lbl val inner iargs acc lid target_ty',
    '| _ ->',
    'match arm_body with',
    '| <"e_match" | _, _> ->',
    'emit_scalar_chain_branch2 emit_e args',
    '| _ -> emit_e ctx env2 lfns next_slot false arm_body acc lid',
    'def emit_scalar_outer_helper_body emit_e ctx env_extra lfns leaf_base types next_slot fb_lbl val params body acc lid target_ty =',
    'emit_scalar_chain_arm emit_e (<ctx, env2, lfns, leaf_base, types, next_slot, fb_lbl, val, param, arm_body, a_grd, l2, target_ty>)',
    'def emit_scalar_inline_call emit_e args =',
    'match find_aot_helper (named_helpers consts) fname with',
    'match kv_get fname sigs with',
    'emit_scalar_helper_extras emit_e ctx env lfns next_slot',
    'emit_scalar_outer_helper_body emit_e ctx env_extra lfns leaf_base',
    'if is_seq then',
    'let a_store = x_store_disp rbp (slot_disp next_slot) rax :: a_body in',
    'let env2 = map_put bname (<next_slot, rty>) env in',
    'emit_e ctx env2 lfns (next_slot + 1) is_tail rest a_store l_body',
    'let a_c = emit_coerce tr target_ty fb_lbl a_rest in',
    'else',
    'let a_c = emit_coerce rty target_ty fb_lbl a_body in',
])
absent("aot-scalar-helper-inline-no-call-region-alloc", aot_scalar_helper, [
    "_vm_alloc", "_aot_alloc", "emit_region_ctor", "emit_region_alloc",
    "emit_region_build", "emit_region_call", "region_rollback_code",
    "vm_off_top", "_aot_call_depth", "x_call", "x_push", "x_pop",
])
aot_scalar_helper_call = region(
    aot_src,
    'def rec emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail plan acc lid =',
    'def emit_scalar_named emit_e ctx env lfns next_slot fb_lbl name val body is_tail acc lid =',
    "aot-scalar-helper-callseq")
ordered("aot-scalar-helper-callseq", aot_scalar_helper_call, [
    'let <_, cur_id, _, _, _, _, lit_tbl, _, _, _> = ctx in',
    '| <"call" | fname, extras> ->',
    'emit_scalar_inline_call emit_e',
    '| <"callseq" | fname, extras, bname, rest> ->',
    'emit_scalar_inline_call emit_e',
])
aot_scalar_helper_slots = region(
    aot_src,
    'def rec named_plan_max_slots ems cur plan =',
    'def rec expr_max_slots cur expr =',
    "aot-scalar-helper-slots")
ordered("aot-scalar-helper-slots", aot_scalar_helper_slots, [
    '| <"call" | _, extras> ->',
    'let a = list_max_slots ems cur extras in',
    'let b = cur + list_len extras in',
    'max2 (max2 a b) (cur + 14)',
    '| <"callseq" | _, extras, _, rest> ->',
    'let k = list_len extras in',
    'let a = max2 (list_max_slots ems cur extras) (cur + k) in',
    'let a2 = max2 a (cur + 14) in',
    'let b = ems (cur + 1) rest in',
    'max2 a2 (max2 (cur + 1) b)',
])
aot_scalar_helper_lookup = region(
    aot_src,
    'def find_aot_helper helpers fname =',
    'def named_let_region_ok_helpers',
    "aot-scalar-helper-lookup")
ordered("aot-scalar-helper-lookup", aot_scalar_helper_lookup, [
    'def find_aot_helper helpers fname =',
    '| <"helper" | hname, p0, body> :: rest ->',
    'if hname == fname then <"some" | [p0], body> else go rest',
    '| <"helper2" | hname, p0, p1, body> :: rest ->',
    'if hname == fname then <"some" | [p0; p1], body> else go rest',
    '| <"helper3" | hname, p0, p1, p2, body> :: rest ->',
    'if hname == fname then <"some" | [p0; p1; p2], body> else go rest',
])

aot_scalar_branch = region(
    aot_src,
    'def scalar_chain_lbl_prefix cur_id =',
    'def emit_scalar_outer_helper_body',
    "aot-scalar-branch-call")
ordered("aot-scalar-branch-call", aot_scalar_branch, [
    'def scalar_chain_lbl_prefix cur_id =',
    'def emit_scalar_chain_branch_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty =',
    'emit_scalar_chain_target emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val inner iargs a_grd l3 target_ty',
    'def emit_scalar_chain_branch emit_e args =',
    'let <a1, l1, ts> = emit_e ctx env2 lfns next_slot false scrut acc lid in',
    'let a2 = x_store_disp rbp (slot_disp scrut_slot) rax :: a1 in',
    'let <env3, ns3, a_pat, l2> =',
    'emit_pat lit_tbl fb_lbl pat scrut_slot ts env2 (next_slot + 1) next_lbl a (l + 1)',
    'plan_guard_code emit_e ctx env3 lfns ns3 next_lbl guard a_pat l2',
    'emit_scalar_chain_branch_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty',
    'let a_bodyc = emit_coerce tb target_ty fb_lbl a_body in',
    'def emit_scalar_chain_arm emit_e args =',
    '| <"e_match" | _, _> ->',
    'emit_scalar_chain_branch2 emit_e args',
])
absent("aot-scalar-branch-no-call-region-alloc", aot_scalar_branch, [
    "_vm_alloc", "_aot_alloc", "emit_region_ctor", "emit_region_alloc",
    "emit_region_build", "emit_region_call", "region_rollback_code",
    "vm_off_top", "_aot_call_depth", "x_call", "x_push", "x_pop",
])

aot_scalar_calllet = region(
    aot_src,
    'def emit_scalar_chain_call_at emit_e ctx env lfns leaf_base types slot fb_lbl val outer_param inner call_args acc lid target_ty =',
    'def emit_scalar_chain_arm emit_e args =',
    "aot-scalar-calllet")
ordered("aot-scalar-calllet", aot_scalar_calllet, [
    'def emit_scalar_chain_call_at emit_e ctx env lfns leaf_base types slot fb_lbl val outer_param inner call_args acc lid target_ty =',
    'if v != outer_param then',
    'emit_scalar_chain_target emit_e ctx env lfns leaf_base types slot fb_lbl val inner iargs acc lid target_ty',
    'def emit_scalar_chain_branch2_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty =',
    'emit_scalar_chain_branch emit_e (<ctx, env3, lfns, leaf_base, types, ns3, fb_lbl, val, outer_param, abody, a_grd, l3, target_ty>)',
    'def emit_scalar_chain_branch2 emit_e args =',
    'emit_scalar_chain_branch2_body emit_e ctx env3 lfns leaf_base types ns3 fb_lbl val outer_param abody a_grd l3 target_ty',
    'def emit_scalar_chain_tail emit_e args =',
    '| <"e_match" | _, _> ->',
    'emit_scalar_chain_branch2 emit_e (<ctx, env, lfns, leaf_base, types, slot, fb_lbl, val, outer_param, expr, acc, lid, target_ty>)',
    'def emit_scalar_chain_after_second emit_e ctx env2 lfns leaf_base types base fb_lbl val outer_param rest2 acc lid target_ty =',
    '| <"e_let" | b3, false, [], rhs3, rest3> ->',
    'emit_scalar_chain_call_at emit_e ctx env2 lfns leaf_base types (base + 2) fb_lbl val outer_param inner3 args3 acc lid target_ty',
    'let a_store3 = x_store_disp rbp (slot_disp (base + 2)) rax :: a3 in',
    'let env3 = map_put b3 (<base + 2, t3>) env2 in',
    'emit_scalar_chain_tail emit_e (<ctx, env3, lfns, leaf_base, types, base + 3, fb_lbl, val, outer_param, rest3, a_store3, l3, target_ty>)',
    'emit_scalar_chain_tail emit_e (<ctx, env2, lfns, leaf_base, types, base + 2, fb_lbl, val, outer_param, rest2, acc, lid, target_ty>)',
    'def emit_scalar_chain_after_first emit_e ctx env1 lfns leaf_base types base fb_lbl val outer_param rest1 acc lid target_ty =',
    '| <"e_let" | b2, false, [], rhs2, rest2> ->',
    'match collect_app rhs2 with',
    '| <"call" | inner2, args2> ->',
    'emit_scalar_chain_call_at emit_e ctx env1 lfns leaf_base types (base + 1) fb_lbl val outer_param inner2 args2 acc lid target_ty',
    'let a_store2 = x_store_disp rbp (slot_disp (base + 1)) rax :: a2 in',
    'let env2 = map_put b2 (<base + 1, t2>) env1 in',
    'emit_scalar_chain_after_second emit_e ctx env2 lfns leaf_base types base fb_lbl val outer_param rest2 a_store2 l2 target_ty',
    'emit_scalar_chain_tail emit_e (<ctx, env1, lfns, leaf_base, types, base + 1, fb_lbl, val, outer_param, rest1, acc, lid, target_ty>)',
    'def emit_scalar_chain_callseq emit_e args =',
    '| <"e_let" | b1, false, [], rhs1, rest1> ->',
    'match collect_app rhs1 with',
    '| <"call" | inner1, args1> ->',
    'emit_scalar_chain_call_at emit_e ctx env2 lfns leaf_base types next_slot fb_lbl val outer_param inner1 args1 acc lid target_ty',
    'let a_store1 = x_store_disp rbp (slot_disp next_slot) rax :: a1 in',
    'let env1 = map_put b1 (<next_slot, t1>) env2 in',
    'emit_scalar_chain_after_first emit_e ctx env1 lfns leaf_base types next_slot fb_lbl val outer_param rest1 a_store1 l1 target_ty',
])
ordered("aot-scalar-calllet-dispatch", region(
    aot_src,
    'def emit_scalar_chain_arm emit_e args =',
    'def emit_scalar_outer_helper_body',
    "aot-scalar-calllet-dispatch"), [
    '| <"e_match" | _, _> ->',
    'emit_scalar_chain_branch2 emit_e args',
    '| <"e_let" | _, false, [], _, _> ->',
    'emit_scalar_chain_callseq emit_e args',
])
absent("aot-scalar-calllet-no-call-region-alloc", aot_scalar_calllet, [
    "_vm_alloc", "_aot_alloc", "emit_region_ctor", "emit_region_alloc",
    "emit_region_build", "emit_region_call", "region_rollback_code",
    "vm_off_top", "_aot_call_depth", "x_call", "x_push", "x_pop",
])

aot_quick_ty = region(
    aot_src,
    'def quick_merge_ty cur tb =',
    'def rec quick_plan_target_ty',
    "aot-quick-branch-ty")
ordered("aot-quick-branch-ty", aot_quick_ty, [
    'def quick_merge_ty cur tb =',
    'def quick_ty_from_opt cur =',
    'def quick_var_ty consts env v =',
    'def quick_app_ty consts std_map sigs expr =',
    'def rec quick_expr_ty consts std_map env sigs expr =',
    '| <"e_let" | bname, false, [], rhs, body> ->',
    'let tr = quick_expr_ty consts std_map env sigs rhs in',
    'quick_expr_ty consts std_map (map_put bname (<0, tr>) env) sigs body',
    '| <"e_match" | _, arms> ->',
    'let tb = quick_expr_ty consts std_map env sigs body in',
    'let nc = quick_merge_ty cur tb in',
    'if nc == <"some" | #tree> then #tree else go rest nc',
    'go arms (<"none" |>)',
    '| <"e_var" | v> -> quick_var_ty consts env v',
    '| <"e_app" | _, _> -> quick_app_ty consts std_map sigs expr',
    'def quick_arms_target_ty consts std_map env sigs arms =',
    'quick_expr_ty consts std_map env sigs <"e_match" | <"e_leaf" |>, arms>',
])

cert_chain_branch = region(
    cert_src,
    'def mc_chain_call_target_allowed helpers fname params pat allowed body =',
    'def mc_chain_branch_arm_region_ok helpers fname params pat guard body =',
    "cert-chain-call-target")
ordered("cert-chain-call-target", cert_chain_branch, [
    'def mc_chain_call_target_allowed helpers fname params pat allowed body =',
    '| <"call" | inner, args> ->',
    'if v != param then',
    'else if inner == fname then',
    'else if mc_name_in inner params then',
    'else if mc_pat_binds_name inner pat then',
    'else if list_len args > 3 then',
    'else if not (mc_chain_extra_args_ok fname inner allowed iargs) then',
    'mc_find_helper helpers inner with',
    'if list_len iparams == list_len args',
    '&& mc_callee_body_ok_params inner iparams ibody',
])
cert_chain_branch_region = region(
    cert_src,
    'def mc_chain_branch_arm_region_ok helpers fname params pat guard body =',
    'export def mc_callee_body_ok_helpers helpers fname params body =',
    "cert-chain-branch-region")
ordered("cert-chain-branch-region", cert_chain_branch_region, [
    'def mc_chain_branch_arm_region_ok helpers fname params pat guard body =',
    'mc_callee_guard_ok_params fname params pat guard',
    'not (mc_helper_binds_any params body)',
    'not (mc_expr_refs_name fname body)',
    'let rec cont allow expr =',
    '| <"e_match" | scrut, arms> ->',
    'mc_callee_expr_pure allow scrut',
    '&& mc_scalar_guard_ok scrut',
    '| <"p_wild" |> -> true',
    '| <"p_bool" | _> -> true',
    '| <"p_num" | _> -> true',
    '| <"p_leaf" |> -> true',
    'mc_callee_expr_pure allow g',
    '&& mc_scalar_guard_ok g',
    'mc_callee_expr_pure allow abody2',
    'mc_chain_call_target_allowed helpers fname params pat allow abody2 with',
    '| <"ok" | _, _, _> -> true',
    '| _ -> cont allow abody2',
    'cont allowed body',
])
ordered("cert-helper-body-branch-region", region(
    cert_src,
    'export def mc_callee_body_ok_helpers helpers fname params body =',
    'def rec mc_call_pat_val_ok val pat =',
    "cert-helper-body-branch-region"), [
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'true',
    'mc_chain_arm_target helpers fname params pat guard abody with',
])

cert_chain_seq_region = region(
    cert_src,
    'def mc_chain_seq_arm_region_ok helpers fname params pat guard body =',
    'export def mc_callee_body_ok_helpers helpers fname params body =',
    "cert-chain-seq-region")
ordered("cert-chain-seq-region", cert_chain_seq_region, [
    'def mc_chain_seq_arm_region_ok helpers fname params pat guard body =',
    'mc_callee_guard_ok_params fname params pat guard',
    'not (mc_helper_binds_any params body)',
    'not (mc_expr_refs_name fname body)',
    'let rec cont allow expr =',
    'if mc_callee_expr_pure allow expr then true',
    '| <"e_match" | scrut, arms> ->',
    'mc_callee_expr_pure allow scrut',
    '&& mc_scalar_guard_ok scrut',
    '| <"p_wild" |> -> true',
    '| <"p_bool" | _> -> true',
    '| <"p_num" | _> -> true',
    '| <"p_leaf" |> -> true',
    'mc_callee_expr_pure allow abody2',
    'mc_chain_call_target_allowed helpers fname params pat allow abody2 with',
    '| _ -> cont allow abody2',
    'let rec go expr allow calls =',
    'mc_chain_call_target_allowed helpers fname params pat allow rhs',
    '| <"ok" | _, _, _> ->',
    'if calls >= 3 then false',
    'else if bname == fname || mc_name_in bname params || mc_name_in bname allow then false',
    'else go rest (bname :: allow) (calls + 1)',
    'if calls > 0 then cont allow expr',
    'go body allowed 0',
])
ordered("cert-helper-body-seq-region", region(
    cert_src,
    'export def mc_callee_body_ok_helpers helpers fname params body =',
    'def rec mc_call_pat_val_ok val pat =',
    "cert-helper-body-seq-region"), [
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'true',
    'else if mc_chain_seq_arm_region_ok helpers fname params pat guard abody then',
    'true',
])
cert_chain_seq_matches = region(
    cert_src,
    'def mc_chain_seq_matches_val helpers fname val params pat body =',
    'def mc_callee_matches_val_helpers helpers fname val params body =',
    "cert-chain-seq-match-val")
ordered("cert-chain-seq-match-val", cert_chain_seq_matches, [
    'def mc_chain_seq_matches_val helpers fname val params pat body =',
    'let rec cont allow expr =',
    '| <"e_match" | _, arms> ->',
    'mc_chain_call_target_allowed helpers fname params pat allow abody with',
    '| <"ok" | _, iparams, ibody> ->',
    '| ip0 :: _ -> mc_callee_matches_val val ip0 ibody',
    '| _ -> cont allow abody',
    'let rec go expr allow =',
    '| <"e_let" | bname, false, [], rhs, rest> ->',
    'mc_chain_call_target_allowed helpers fname params pat allow rhs with',
    '| <"ok" | _, iparams, ibody> ->',
    '| ip0 :: _ ->',
    'mc_callee_matches_val val ip0 ibody',
    '&& go rest (bname :: allow)',
    '| _ -> cont allow expr',
])
ordered("cert-matches-val-seq", region(
    cert_src,
    'def mc_callee_matches_val_helpers helpers fname val params body =',
    'export def mc_plan_call_region_ok helpers name val fname extras =',
    "cert-matches-val-seq"), [
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'mc_chain_branch_matches_val helpers fname val params pat abody',
    'else if mc_chain_seq_arm_region_ok helpers fname params pat guard abody then',
    'mc_chain_seq_matches_val helpers fname val params pat abody',
])
cert_seq_scalar = region(
    cert_src,
    '  let seq_call_scalar_ok fname params pextras pat abody =',
    '  let arm_scalar_ok fname params pextras pat guard abody =',
    "cert-scalar-seq-calllet")
ordered("cert-scalar-seq-calllet", cert_seq_scalar, [
    'let seq_call_scalar_ok fname params pextras pat abody =',
    'not (mc_helper_binds_any params abody)',
    'not (mc_expr_refs_name fname abody)',
    'let rec cont pvs allow budget depth expr =',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden budget expr then true',
    'else if budget <= 0 || depth <= 0 then false',
    '| <"e_match" | scrut, arms> ->',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden budget scrut',
    'let rem = budget - 1 in',
    '| <"p_wild" |> -> true',
    '| <"p_bool" | _> -> true',
    '| <"p_num" | _> -> true',
    '| <"p_leaf" |> -> true',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden rem abody2',
    'mc_chain_call_target_allowed helpers fname params pat allow abody2 with',
    '| <"ok" | _, iparams, ibody> ->',
    'inner_body_scalar_ok iparams ibody',
    '| _ ->',
    'depth > 1',
    '&& cont pvs allow rem (depth - 1) abody2',
    'let rec go expr pvs allow budget calls =',
    'mc_chain_call_target_allowed helpers fname params pat allow rhs with',
    '| <"ok" | _, iparams, ibody> ->',
    'if calls >= 3 || budget <= 0 then false',
    'else if mc_name_in bname allow || mc_name_in bname forbidden then false',
    'else if not (inner_body_scalar_ok iparams ibody) then false',
    'else',
    'go rest (bname :: pvs) (bname :: allow) (budget - 1) (calls + 1)',
    'if calls > 0 then cont pvs allow budget 2 expr',
    'go abody pvars allowed 4 0',
])
ordered("cert-arm-seq-fallback", region(
    cert_src,
    '  let arm_scalar_ok fname params pextras pat guard abody =',
    '  let rec call_ok fname extras =',
    "cert-arm-seq-fallback"), [
    '| _ ->',
    'branch_scalar_ok fname params pextras pat abody',
    '|| seq_call_scalar_ok fname params pextras pat abody',
])
cert_seq_keys = region(
    cert_src,
    'def mc_chain_call_key helpers fname params pat allowed rhs =',
    'def mc_chain_arm_key helpers fname params pat guard body =',
    "cert-chain-seq-keys")
ordered("cert-chain-seq-keys", cert_seq_keys, [
    'def mc_chain_call_key helpers fname params pat allowed rhs =',
    'mc_chain_call_target_allowed helpers fname params pat allowed rhs with',
    '| <"ok" | inner, iparams, ibody> ->',
    'mc_callee_summary_params inner iparams ibody',
    '| _ -> <"pure-tail" | mc_expr_key rhs>',
    'def rec mc_chain_cont_call_keys helpers fname params pat allowed expr =',
    '| <"e_match" | _, arms> ->',
    'mc_chain_call_target_allowed helpers fname params pat allowed abody with',
    '| _ ->',
    '<"e_match" | _, _> ->',
    '<"branch-tail" | mc_expr_key abody,',
    'mc_chain_cont_call_keys helpers fname params pat allowed abody',
    '| _ -> <"pure-arm" | mc_expr_key abody>',
    'def rec mc_chain_seq_call_keys_walk helpers fname params pat allowed body =',
    '| <"e_let" | bname, false, [], rhs, rest> ->',
    'mc_chain_call_target_allowed helpers fname params pat allowed rhs with',
    '| <"ok" | inner, iparams, ibody> ->',
    'let allowed1 = bname :: allowed in',
    '<"chain-call" | inner, iparams,',
    'mc_callee_summary_params inner iparams ibody,',
    'mc_expr_key rhs>];',
    'mc_chain_seq_call_keys_walk helpers fname params pat allowed1 rest',
    '| _ -> mc_chain_cont_call_keys helpers fname params pat allowed body)',
    '| _ -> mc_chain_cont_call_keys helpers fname params pat allowed body',
    'def mc_chain_seq_call_keys helpers fname params pat allowed body =',
    'mc_chain_seq_call_keys_walk helpers fname params pat allowed body',
])
ordered("cert-chain-arm-key-calllet", region(
    cert_src,
    'def mc_chain_arm_key helpers fname params pat guard body =',
    'def mc_chain_keys helpers fname params body =',
    "cert-chain-arm-key-calllet"), [
    '| <"e_let" | _, false, [], _, _> ->',
    '<"call-chain" | mc_expr_key body,',
    'mc_chain_seq_call_keys helpers fname params pat allowed body>',
])

cert_branch_scalar = region(
    cert_src,
    '  let branch_scalar_ok fname params pextras pat abody =',
    '  let arm_scalar_ok fname params pextras pat guard abody =',
    "cert-scalar-branch-call")
ordered("cert-scalar-branch-call", cert_branch_scalar, [
    'let branch_scalar_ok fname params pextras pat abody =',
    'not (mc_helper_binds_any params abody)',
    'not (mc_expr_refs_name fname abody)',
    'let rec cont pvs allow budget depth expr =',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden budget expr then true',
    'else if budget <= 0 || depth <= 0 then false',
    '| <"e_match" | scrut, arms> ->',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden budget scrut',
    'let rem = budget - 1 in',
    '| <"p_wild" |> -> true',
    '| <"p_bool" | _> -> true',
    '| <"p_num" | _> -> true',
    '| <"p_leaf" |> -> true',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden rem g',
    'mc_callee_expr_scalar_inline_ok',
    'pvs pextras forbidden rem abody2',
    'mc_chain_call_target_allowed helpers fname params pat allow abody2 with',
    '| <"ok" | _, iparams, ibody> ->',
    'inner_body_scalar_ok iparams ibody',
    '| _ ->',
    'depth > 1',
    '&& cont pvs allow rem (depth - 1) abody2',
    'match abody with',
    '| <"e_match" | _, _> -> cont pvars allowed 4 2 abody',
    '| _ -> false',
])
ordered("cert-arm-scalar-branch-fallback", region(
    cert_src,
    '  let arm_scalar_ok fname params pextras pat guard abody =',
    '  let rec call_ok fname extras =',
    "cert-arm-scalar-branch-fallback"), [
    '| <"ok" | _inner, iparams, ibody> ->',
    'inner_body_scalar_ok iparams ibody',
    '| _ -> branch_scalar_ok fname params pextras pat abody',
])
cert_branch_keys = region(
    cert_src,
    'def rec mc_chain_branch_arm_keys helpers fname params pat allowed body =',
    'def mc_chain_arm_key helpers fname params pat guard body =',
    "cert-chain-branch-keys")
ordered("cert-chain-branch-keys", cert_branch_keys, [
    'def rec mc_chain_branch_arm_keys helpers fname params pat allowed body =',
    '| <"arm" | _, _, abody> :: rest ->',
    'mc_chain_call_target_allowed helpers fname params pat allowed abody with',
    '| <"ok" | inner, iparams, ibody> ->',
    'mc_callee_summary_params inner iparams ibody',
    '| _ ->',
    '| <"e_match" | _, _> ->',
    '<"branch-tail" | mc_expr_key abody,',
    'mc_chain_branch_arm_keys helpers fname params pat allowed abody',
    '| _ -> <"pure-arm" | mc_expr_key abody>',
])
ordered("cert-chain-arm-key-branch", region(
    cert_src,
    'def mc_chain_arm_key helpers fname params pat guard body =',
    'def mc_chain_keys helpers fname params body =',
    "cert-chain-arm-key-branch"), [
    '| <"e_match" | _, _> ->',
    'let allowed =',
    '| _ :: extras -> list_concat [mc_pat_var_names pat; extras]',
    'mc_chain_branch_arm_keys helpers fname params pat allowed body>',
])
cert_branch_matches = region(
    cert_src,
    'def mc_chain_branch_matches_val helpers fname val params pat body =',
    'def mc_callee_matches_val_helpers helpers fname val params body =',
    "cert-chain-branch-match-val")
ordered("cert-chain-branch-match-val", cert_branch_matches, [
    'def mc_chain_branch_matches_val helpers fname val params pat body =',
    'let rec cont allow expr =',
    'mc_chain_call_target_allowed helpers fname params pat allow abody with',
    '| <"ok" | _, iparams, ibody> ->',
    '| ip0 :: _ -> mc_callee_matches_val val ip0 ibody',
    '| _ -> cont allow abody',
    '| <"e_match" | _, _> -> cont allowed body',
])
ordered("cert-matches-val-branch", region(
    cert_src,
    'def mc_callee_matches_val_helpers helpers fname val params body =',
    'export def mc_plan_call_region_ok helpers name val fname extras =',
    "cert-matches-val-branch"), [
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'mc_chain_branch_matches_val helpers fname val params pat abody',
])

cert_block = region(cert_src, 'export def mc_params_bind_name name ps =',
                    'export def mc_named_block_plan name body =',
                    "cert-block-decode")
ordered("cert-block-decode", cert_block, [
    'export def rec mc_expr_binds_name name expr =',
    '| <"e_let" | bname, _, params, val, body> ->',
    'bname == name',
    '| <"e_match" | scrut, arms> ->',
    'mc_pat_binds_name name pat',
    '| <"e_fn" | params, body> ->',
    'def mc_if_parts arms =',
    "| [<\"arm\" | <\"p_bool\" | true>, <>, te>;",
    "   <\"arm\" | <\"p_bool\" | false>, <>, ee>] ->",
    'export def rec mc_decode_plan name allow_inert body =',
    '| <"e_let" | bname, false, [], rhs, rest> ->',
    'if bname == name then <"bad" | "intervening-shadow">',
    'else if mc_expr_refs_name name rhs then <"bad" | "intervening-escape">',
    'else if mc_expr_binds_name name rhs then <"bad" | "intervening-shadow">',
    '| <"lets" | lets, tail> ->',
    '<"lets" | <"letbind" | bname, rhs> :: lets, tail>',
    '| <"e_match" | scrut, arms> ->',
    'if mc_expr_refs_name name scrut then <"bad" | "cond-escape">',
    'else if mc_expr_binds_name name scrut then <"bad" | "cond-shadow">',
    '<"ok" | <"branch" | scrut, tp, ep>>',
    'if mc_expr_binds_name name body then <"bad" | "branch-shadow">',
    'else <"ok" | <"match" | body>>',
    'export def mc_decode_named_block name body =',
    'mc_decode_plan name false body',
])
cert_block_witness = region(cert_src, 'def rec mc_plan_key plan =',
                            'def mc_named_id_known id =',
                            "cert-block-witness")
ordered("cert-block-witness", cert_block_witness, [
    '| <"lets" | lets, next> ->',
    '<"plan-lets" | mc_letbind_keys lets, mc_plan_key next>',
    '| <"match" | body> ->',
    '| <"branch" | cond, tp, ep> ->',
    '<"plan-branch" | mc_expr_key cond, mc_plan_key tp, mc_plan_key ep>',
    '| <"inert" | expr> -> <"plan-inert" | mc_expr_key expr>',
    'def mc_branch_flow_witness name body =',
    '<"branch-flow" | name, mc_plan_key (mc_named_block_plan name body)>',
    'def mc_intervening_witness name body =',
    'let lets = mc_named_block_lets name body in',
    '<"intervening-lets" | name, list_len lets, mc_letbind_keys lets>',
])
cert_plan_pred = region(cert_src, 'def rec mc_plan_let_names lets =',
                        '-- ── Scalar replacement / no-allocation certificate analysis',
                        "cert-plan-region-pred")
ordered("cert-plan-region-pred", cert_plan_pred, [
    'def rec mc_plan_let_names lets =',
    'def rec mc_plan_bound_names plan =',
    '| <"lets" | lets, next> ->',
    'list_concat [mc_plan_let_names lets; mc_plan_bound_names next]',
    '| <"switch" | _, arms> ->',
    'list_concat [mc_pat_var_names pat;',
    'mc_plan_bound_names bp; go rest]',
    'def rec mc_plan_region_ok_shadows helpers name val shadows plan =',
    '| <"lets" | _, next> ->',
    'mc_plan_region_ok_shadows helpers name val shadows next',
    '| <"match" | match_body> ->',
    'mc_body_is_match_on name match_body',
    '&& not (mc_arms_refs_name name (mc_arms_of_body match_body))',
    '&& not (mc_arms_bind_name name (mc_arms_of_body match_body))',
    '&& mc_arms_region_ok val (mc_arms_of_body match_body)',
    '| <"branch" | cond, tp, ep> ->',
    'not (mc_expr_refs_name name cond)',
    '&& not (mc_expr_binds_name name cond)',
    '&& mc_plan_region_ok_shadows helpers name val shadows tp',
    '&& mc_plan_region_ok_shadows helpers name val shadows ep',
    '| <"call" | fname, extras> ->',
    'not (mc_name_in fname shadows)',
    '&& mc_plan_call_region_ok helpers name val fname extras',
    '| <"callseq" | fname, extras, bname, rest> ->',
    'not (mc_name_in fname shadows)',
    '&& bname != name',
    '&& not (mc_expr_refs_name name rest)',
    '&& not (mc_expr_binds_name name rest)',
    '&& mc_plan_call_region_ok helpers name val fname extras',
    '| <"inert" | expr> ->',
    'not (mc_expr_refs_name name expr)',
    '&& not (mc_expr_binds_name name expr)',
    'def rec mc_plan_region_ok helpers name val plan =',
    'mc_plan_region_ok_shadows helpers name val [] plan',
    'export def mc_named_let_region_ok_helpers helpers name val body =',
    'mc_plan_region_ok_shadows helpers name val',
    '(mc_plan_bound_names plan) plan',
])
aot_block_emit = region(aot_src, 'def emit_region_eval_leaves',
                        'def emit_region_match_arms emit_e',
                        "aot-block-region-emit")
ordered("aot-block-region-emit", aot_block_emit, [
    'let <_, _, _, _, _, _, _, _, fb_lbl, _> = ctx in',
    'let <a1, l1, t1> = emit_e ctx env lfns eval_slot false leaf a l in',
    'let a2 = x_store_disp rbp (slot_disp (leaf_base + idx)) rax :: a1t in',
    'def emit_region_alloc ctx fb_lbl next_slot val scrut_slot base_slot acc lid =',
    'x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp base_slot) rax',
    'emit_region_build fb_lbl lbl_prefix val next_slot 0 lid a1',
    'def emit_named_intervening_lets emit_e ctx env lfns next_slot lets acc lid =',
    'let <a1, l1, tv> = emit_e ctx env0 lfns slot false rhs a l in',
    'go rest (slot + 1) (map_put bname (<slot, tv>) env0) a2 l1',
])
aot_plan_helpers = region(aot_src, 'def plan_guard_code emit_e ctx env lfns next_slot next_lbl guard a lid =',
                          'def rec emit_scalar_plan', "aot-plan-guard-helper")
ordered("aot-plan-guard-helper", aot_plan_helpers, [
    'match guard with',
    '| <> -> <a, lid>',
    '| <g> ->',
    'let agb = emit_coerce tg #bool next_lbl ag in',
    '<rev_prepend [x_test_rr rax rax; x_jz next_lbl] agb, lg>',
    'def plan_arm_irrefutable pat guard =',
    'is_irrefutable_pat pat',
])
aot_scalar_branch = region(aot_src, 'def rec emit_scalar_plan',
                           'def emit_scalar_named', "aot-branch-scalar-plan")
ordered("aot-branch-scalar-plan", aot_scalar_branch, [
    '| <"lets" | lets, next> ->',
    'emit_named_intervening_lets emit_e ctx env lfns next_slot lets acc lid',
    'emit_scalar_plan emit_e ctx env2 lfns leaf_base types slot2 fb_lbl val target_ty is_tail next a1 l1',
    '| <"match" | match_body> ->',
    'scalar_bind_tree next_lbl val pat leaf_base types env a (l + 1)',
    '| <"branch" | cond, tp, ep> ->',
    'let <a_cond, l1, tc> = emit_e ctx env lfns next_slot false cond acc lid in',
    'let a_bool = emit_coerce tc #bool fb_lbl a_cond in',
    'let a_test = rev_prepend [x_test_rr rax rax; x_jz else_lbl] a_bool in',
    'emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail tp a_test (l1 + 2)',
    'let a_then_j = x_jmp join_lbl :: a_then in',
    'let a_else_start = x_label else_lbl :: a_then_j in',
    'emit_scalar_plan emit_e ctx env lfns leaf_base types next_slot fb_lbl val target_ty is_tail ep a_else_start l_then',
    '<x_label join_lbl :: a_else, l_else, target_ty>',
    '| <"inert" | expr> ->',
])
absent("aot-branch-scalar-no-alloc", aot_scalar_branch, [
    "_vm_alloc", "_aot_alloc", "emit_region_ctor", "emit_region_alloc",
    "emit_region_build", "vm_off_top", "region_rollback_code",
])
aot_region_branch = region(aot_src, 'def rec emit_region_plan',
                           'def emit_region_named', "aot-branch-region-plan")
ordered("aot-branch-region-plan", aot_region_branch, [
    '| <"lets" | lets, next> ->',
    'emit_named_intervening_lets emit_e ctx env lfns next_slot lets acc lid',
    '| <"match" | match_body> ->',
    'emit_region_alloc ctx fb_lbl leaf_base val scrut_slot base_slot acc lid',
    'emit_region_match_arms emit_e ctx env lfns scrut_slot #tree next_slot is_tail arms target_ty end_lbl base_slot a_alloc (l_alloc + 2)',
    '| <"branch" | cond, tp, ep> ->',
    'let <a_cond, l1, tc> = emit_e ctx env lfns next_slot false cond acc lid in',
    'let a_bool = emit_coerce tc #bool fb_lbl a_cond in',
    'let a_test = rev_prepend [x_test_rr rax rax; x_jz else_lbl] a_bool in',
    'emit_region_plan emit_e ctx env lfns leaf_base base_slot scrut_slot next_slot val fb_lbl target_ty is_tail tp a_test (l1 + 2)',
    'let a_then_j = x_jmp join_lbl :: a_then in',
    'emit_region_plan emit_e ctx env lfns leaf_base base_slot scrut_slot next_slot val fb_lbl target_ty is_tail ep a_else_start l_then',
    '<x_label join_lbl :: a_else, l_else, target_ty>',
    '| <"switch" | scrut, arms> ->',
    'let <a_s, l_s, ts> = emit_e ctx env lfns next_slot false scrut acc lid in',
    'emit_pat lit_tbl fb_lbl pat scrut_slot ts env (scrut_slot + 1) next_lbl a (l + 1)',
    'emit_region_plan emit_e ctx env2 lfns leaf_base base_slot scrut_slot ns2 val fb_lbl target_ty is_tail bp a_grd l2',
    'go arms a_store (l_s + 2)',
    '| <"callseq" | fname, extras, bname, rest> ->',
    'let a_store = x_store_disp rbp (slot_disp next_slot) rax :: a_rb in',
    'let env2 = map_put bname (<next_slot, rty>) env in',
    'emit_e ctx env2 lfns (next_slot + 1) is_tail rest a_store l_call',
    '| <"inert" | expr> ->',
])
aot_region_named = region(aot_src, 'def emit_region_named',
                          '-- Main expression emitter: returns',
                          "aot-branch-region-named")
ordered("aot-branch-region-named", aot_region_named, [
    'let plan = named_block_plan name body in',
    'let lc = region_leaf_count val in',
    'let base_slot = next_slot + lc in',
    'let scrut_slot = base_slot + 1 in',
    'let plan_slot = scrut_slot + 1 in',
    'emit_region_eval_leaves emit_e ctx env lfns next_slot plan_slot val acc lid',
    'emit_region_plan emit_e ctx env lfns next_slot base_slot scrut_slot plan_slot val fb_lbl target_ty is_tail plan a_leaf l_leaf',
])
cert_switch_decode = region(cert_src, 'def mc_switch_guard_ok name guard =',
                            'export def mc_named_block_plan name body =',
                            "cert-switch-decode")
ordered("cert-switch-decode", cert_switch_decode, [
    'def mc_switch_guard_ok name guard =',
    'if mc_expr_refs_name name g then <"bad" | "guard-escape">',
    'else if mc_expr_binds_name name g then <"bad" | "guard-shadow">',
    'if mc_expr_refs_name name scrut then <"bad" | "scrut-escape">',
    'else if mc_expr_binds_name name scrut then <"bad" | "scrut-shadow">',
    'else if list_len arms == 0 then <"bad" | "switch-no-arms">',
    'if mc_pat_binds_name name pat then <"bad" | "pattern-shadow">',
    'match mc_decode_plan name true body with',
    '<"plan-arm" | pat, grd, bp> :: bps>',
    '<"ok" | <"switch" | scrut, bps>>',
])
cert_switch_witness = region(cert_src, 'def mc_plan_guard_key guard =',
                             'def mc_named_id_known id =',
                             "cert-switch-witness")
ordered("cert-switch-witness", cert_switch_witness, [
    'def mc_plan_guard_key guard =',
    '| <"switch" | scrut, arms> ->',
    '<"plan-arm" | mc_pat_key pat, mc_plan_guard_key guard,',
    '<"plan-switch" | mc_expr_key scrut, go arms>',
    'def rec mc_plan_has_switch plan =',
    '| <"switch" | _, _> -> true',
    'def mc_match_flow_witness name body =',
    '<"match-flow" | name, mc_plan_key (mc_named_block_plan name body)>',
    'def mc_require_match_flow name body obs =',
    'if mc_plan_has_switch plan then',
    'mc_require_obl "match-flow" (mc_match_flow_witness name body) obs',
    'else not (mc_obl_has_id "match-flow" obs)',
])
cert_switch_validate = region(cert_src, 'def rec mc_plan_region_ok helpers name val plan =',
                              'export def mc_named_let_region_ok name val body =',
                              "cert-switch-region-validate")
ordered("cert-switch-region-validate", cert_switch_validate, [
    '| <"switch" | scrut, arms> ->',
    'not (mc_pat_binds_name name pat)',
    'not (mc_expr_refs_name name scrut)',
    '&& not (mc_expr_binds_name name scrut)',
    '&& list_len arms > 0',
])
aot_switch_size = region(aot_src, 'def rec named_plan_max_slots ems cur plan =',
                         'def rec expr_max_slots cur expr =',
                         "aot-switch-slots")
ordered("aot-switch-slots", aot_switch_size, [
    '| <"switch" | scrut, arms> ->',
    'let c2 = cur + 1 + pat_slot_count pat in',
    'let cg = match guard with | <g> -> ems c2 g | _ -> c2 in',
    'let cb = named_plan_max_slots ems c2 bp in',
    'max2 a (go arms cur)',
])
aot_switch_target = region(aot_src, 'def rec quick_plan_target_ty consts std_map env sigs plan =',
                           'def rec emit_list_build', "aot-switch-target-ty")
ordered("aot-switch-target-ty", aot_switch_target, [
    '| <"switch" | _, arms> ->',
    'let tb = quick_plan_target_ty consts std_map env sigs bp in',
    '<"some" | c> -> <"some" | unify_rep c tb>',
    'go arms (<"none" |>)',
])
cert_callee_pure = region(cert_src, '-- ── Single-hop interprocedural helper call summaries',
                          'def rec mc_plan_first_match plan =',
                          "cert-callee-summary")
ordered("cert-callee-summary", cert_callee_pure, [
    'export def rec mc_callee_expr_pure allowed expr =',
    '| <"e_var" | v> -> mc_name_in v allowed',
    '| <"e_binop" | op, a, b> ->',
    'mc_callee_op_pure op',
    '| <"e_let" | bname, false, [], rhs, body> ->',
    'mc_callee_expr_pure (bname :: allowed) body',
    '| _ -> false',
    'export def rec mc_scalar_guard_ok expr =',
    '| <"e_var" | _> -> true',
    '| <"e_binop" | op, a, b> ->',
    'mc_scalar_guard_ok a && mc_scalar_guard_ok b',
    'def rec mc_names_distinct xs =',
    'def mc_helper_params_ok fname params =',
    'list_len params <= 3',
    'def rec mc_helper_pat_binds_any names pat =',
    'def rec mc_helper_binds_any names expr =',
    'export def mc_callee_guard_ok_params fname params pat guard =',
    '| param :: extras ->',
    'mc_scalar_guard_ok g',
    'mc_callee_expr_pure',
    '(list_concat [mc_pat_var_names pat; extras]) g',
    'not (mc_expr_refs_name param g)',
    'not (mc_expr_refs_name fname g)',
    'not (mc_helper_binds_any params g)',
    'export def mc_callee_guard_ok fname param pat guard =',
    'mc_callee_guard_ok_params fname [param] pat guard',
    'def mc_callee_arm_ok_params fname params pat guard body =',
    'mc_callee_guard_ok_params fname params pat guard',
    '&& not (mc_helper_pat_binds_any params pat)',
    '&& not (mc_pat_binds_name fname pat)',
    '&& not (mc_expr_refs_name param body)',
    '&& not (mc_helper_binds_any params body)',
    '&& not (mc_expr_binds_name fname body)',
    '&& mc_callee_expr_pure (list_concat [mc_pat_var_names pat; extras]) body',
    'export def mc_callee_body_ok_params fname params body =',
    'if not (mc_helper_params_ok fname params) then false',
    '| <"e_match" | <"e_var" | v>, arms> ->',
    'mc_callee_arm_ok_params fname params pat guard abody',
    'export def mc_callee_body_ok fname param body =',
    'mc_callee_body_ok_params fname [param] body',
    '| <"helper" | hname, p0, body> :: rest ->',
    'if hname == fname then <"some" | [p0], body> else go rest',
    '| <"helper2" | hname, p0, p1, body> :: rest ->',
    'if hname == fname then <"some" | [p0; p1], body> else go rest',
    '| <"helper3" | hname, p0, p1, p2, body> :: rest ->',
    'if hname == fname then <"some" | [p0; p1; p2], body> else go rest',
    'def rec mc_chain_arg_expr_ok outer_fname inner_fname allowed expr =',
    'mc_name_in v allowed && v != outer_fname && v != inner_fname',
    'def rec mc_chain_extra_args_ok outer_fname inner_fname allowed extras =',
    'def mc_chain_call_target_allowed helpers fname params pat allowed body =',
    '| <"call" | inner, args> ->',
    'if v != param then <"none" |>',
    'else if inner == fname then <"none" |>',
    'else if mc_name_in inner params then <"none" |>',
    'else if mc_pat_binds_name inner pat then <"none" |>',
    'else if list_len args > 3 then <"none" |>',
    'else if not (mc_chain_extra_args_ok fname inner allowed iargs) then',
    'else if mc_expr_binds_name inner body then <"none" |>',
    '| <"some" | iparams, ibody> ->',
    'if list_len iparams == list_len args',
    '&& mc_callee_body_ok_params inner iparams ibody',
    'then <"ok" | inner, iparams, ibody>',
    'def mc_chain_arm_target helpers fname params pat guard body =',
    '| _param :: extras ->',
    'if not (mc_callee_guard_ok_params fname params pat guard) then',
    'else if mc_helper_pat_binds_any params pat then <"none" |>',
    'else if mc_helper_binds_any params body then <"none" |>',
    'let allowed = list_concat [mc_pat_var_names pat; extras] in',
    'mc_chain_call_target_allowed helpers fname params pat allowed body',
    'export def mc_callee_body_ok_helpers helpers fname params body =',
    'if mc_callee_arm_ok_params fname params pat guard abody then',
    'true',
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'true',
    'else',
    '(match mc_chain_arm_target helpers fname params pat guard abody with',
    '| <"ok" | _, _, _> -> true',
    'def rec mc_call_extras_ok x fname extras =',
    'def mc_callee_matches_val_helpers helpers fname val params body =',
    'if not (mc_call_pat_val_ok val pat) then false',
    'else if mc_callee_arm_ok_params fname params pat guard abody then',
    'else if mc_chain_branch_arm_region_ok helpers fname params pat guard abody then',
    'mc_chain_branch_matches_val helpers fname val params pat abody',
    'else',
    'match mc_chain_arm_target helpers fname params pat guard abody with',
    '| <"ok" | inner, iparams, ibody> ->',
    'mc_callee_matches_val val ip0 ibody',
    'export def mc_plan_call_region_ok helpers name val fname extras =',
    'match mc_find_helper helpers fname with',
    '| <"some" | params, cbody> ->',
    'list_len params == list_len extras + 1',
    '&& mc_callee_body_ok_helpers helpers fname params cbody',
    '&& mc_callee_matches_val_helpers helpers fname val params cbody',
])
cert_callee_witness = region(cert_src, 'def mc_callee_arm_guard_key arm =',
                             'def mc_plan_guard_key guard =',
                             "cert-callee-witness")
ordered("cert-callee-witness", cert_callee_witness, [
    'def mc_callee_arm_guard_key arm =',
    '| <g> -> <"guard" | mc_expr_key g>',
    'def rec mc_callee_guard_keys arms =',
    'def mc_callee_body_guard_keys body =',
    'export def mc_callee_summary_params fname params body =',
    'if mc_callee_body_ok_params fname params body then',
    '<"callee-summary" | fname, params,',
    '<"pure-scalar" | mc_callee_body_guard_keys body>,',
    'mc_expr_key body>',
    'else',
    '<"callee-rejected" | fname,',
    'mc_callee_reject_reason_params fname params body>',
    'export def mc_verify_callee_summary_params fname params body summary =',
    'mc_callee_body_ok_params fname params body',
    '&& summary == mc_callee_summary_params fname params body',
    'export def mc_callee_summary fname param body =',
    'mc_callee_summary_params fname [param] body',
    'export def mc_verify_callee_summary fname param body summary =',
    'mc_verify_callee_summary_params fname [param] body summary',
    'def mc_chain_arm_key helpers fname params pat guard body =',
    '| <"ok" | inner, iparams, ibody> ->',
    '<"chain" | inner, iparams,',
    'mc_callee_summary_params inner iparams ibody,',
    'def mc_chain_keys helpers fname params body =',
    'export def mc_callee_summary_helpers helpers fname params body =',
    'if mc_callee_body_ok_params fname params body then',
    'mc_callee_summary_params fname params body',
    'else if mc_callee_body_ok_helpers helpers fname params body then',
    '<"callee-summary" | fname, params,',
    '<"pure-chain" | mc_chain_keys helpers fname params body>,',
    'export def mc_verify_callee_summary_helpers helpers fname params body summary =',
    '&& summary == mc_callee_summary_helpers helpers fname params body',
])
cert_call_witness = region(cert_src, 'def rec mc_plan_has_call plan =',
                           'def mc_named_id_known id =',
                           "cert-call-witness")
ordered("cert-call-witness", cert_call_witness, [
    '| <"call" | _, _> -> true',
    '| <"callseq" | _, _, _, _> -> true',
    'def mc_call_summary_entry helpers fname extras =',
    '<"call-summary" | fname, arg_keys extras,',
    'mc_callee_summary_helpers helpers fname params cbody>',
    '<"call-summary-unknown" | fname, arg_keys extras>',
    'def mc_callee_summary_witness helpers name body =',
    '<"callee-summary" | name,',
    'def mc_require_callee_summary helpers name body obs =',
    'mc_require_obl "callee-summary" (mc_callee_summary_witness helpers name body) obs',
    'else not (mc_obl_has_id "callee-summary" obs)',
])
aot_callee_helpers = region(aot_src, 'def named_helpers consts =',
                            'def named_let_region_ok_helpers',
                            "aot-callee-helpers")
ordered("aot-callee-helpers", aot_callee_helpers, [
    'match kv_get "$aot_helpers" consts with',
    '| <"some" | hs> -> hs',
])
aot_collect_helpers = region(aot_src, 'def make_aot_helper name pnames body =',
                             'def compile_aot_from_items',
                             "aot-callee-map")
ordered("aot-callee-map", aot_collect_helpers, [
    'def make_aot_helper name pnames body =',
    '| [p0] -> <"some" | <"helper" | name, p0, body>>',
    '| [p0; p1] -> <"some" | <"helper2" | name, p0, p1, body>>',
    '| [p0; p1; p2] -> <"some" | <"helper3" | name, p0, p1, p2, body>>',
    '| _ -> <"none" |>',
    'def collect_aot_helpers elig_defs =',
    '<"elig" | _, name, _, ptypes, _, body> :: rest ->',
    'let pnames = ptype_names ptypes in',
    'match make_aot_helper name pnames body with',
    '| <"some" | h> -> h :: acc',
    'go rest acc2',
    'go elig_defs []',
])
aot_map_wire = region(aot_src, 'let <elig_defs, fn_ids> = collect_elig',
                      'let rec build_lits xs pool =', "aot-callee-wire")
ordered("aot-callee-wire", aot_map_wire, [
    'let helpers = collect_aot_helpers elig_defs in',
    'let consts2 = map_put "$aot_helpers" helpers consts in',
])
aot_call_emit = region(aot_src, 'def rec emit_region_plan',
                       'def emit_region_named', "aot-call-region-emit")
ordered("aot-call-region-emit", aot_call_emit, [
    '| <"call" | fname, extras> ->',
    'emit_region_alloc ctx fb_lbl leaf_base val scrut_slot base_slot acc lid',
    'emit_region_call emit_e ctx env lfns fname scrut_slot next_slot',
    'extras a_alloc l_alloc',
    'let a_rb = region_rollback_code base_slot a_call in',
    'let a_c = emit_coerce rty target_ty fb_lbl a_rb in',
    '<a_c, l_call, target_ty>',
    '| <"callseq" | fname, extras, bname, rest> ->',
    'let a_store = x_store_disp rbp (slot_disp next_slot) rax :: a_rb in',
    'let env2 = map_put bname (<next_slot, rty>) env in',
    'emit_e ctx env2 lfns (next_slot + 1) is_tail rest a_store l_call',
])
aot_call_helper = region(aot_src, 'def emit_region_pop_args arity fb_lbl acc =',
                         'def rec emit_region_plan', "aot-call-helper")
ordered("aot-call-helper", aot_call_helper, [
    'def emit_region_pop_args arity fb_lbl acc =',
    '| 1 -> x_pop rdi :: acc',
    '| 2 -> rev_prepend [x_pop rsi; x_pop rdi] acc',
    '| 3 -> rev_prepend [x_pop rdx; x_pop rsi; x_pop rdi] acc',
    'def emit_region_invoke callee_lbl fb_lbl rty arity acc lid =',
    'x_call callee_lbl;',
    'x_test_rr rdx rdx; x_jnz fb_lbl',
    'def emit_region_load_arg arg_slot pt fb_lbl acc =',
    'emit_coerce #tree pt fb_lbl',
    'def emit_region_push_arg emit_e ctx env lfns slot expr pt fb_lbl acc lid =',
    'let <a1, l1, t1> = emit_e ctx env lfns slot false expr acc lid in',
    'let a2 = emit_coerce t1 pt fb_lbl a1 in',
    'def emit_region_call emit_e ctx env lfns fname arg_slot next_slot extras acc lid =',
    'let <_, _, _, fn_ids, sigs, _, _, _, fb_lbl, _> = ctx in',
    '<"some" | <"sig" | ptypes, rty>> ->',
    'if callee_id < 0 then <x_jmp fb_lbl :: acc, lid, rty>',
    'let callee_lbl = "_aot_fn_" ++ int_to_bytes callee_id in',
    '| [<_, pt0>] ->',
    'emit_region_invoke callee_lbl fb_lbl rty 1 (x_push rax :: a0) lid',
    '| [<_, pt0>; <_, pt1>] ->',
    'emit_region_push_arg emit_e ctx env lfns next_slot',
    'emit_region_invoke callee_lbl fb_lbl rty 2 a2 l2',
    '| [<_, pt0>; <_, pt1>; <_, pt2>] ->',
    'emit_region_push_arg emit_e ctx env lfns next_slot',
    'emit_region_push_arg emit_e ctx env lfns (next_slot + 1)',
    'emit_region_invoke callee_lbl fb_lbl rty 3 a3 l3',
    '| _ -> <x_jmp fb_lbl :: acc, lid, rty>',
])
cert_loop_analysis = region(cert_src, 'def mc_loop_protected_binds prot pat =',
                            'export def mc_loop_body_ok fname params body =',
                            "cert-loop-analysis")
ordered("cert-loop-analysis", cert_loop_analysis, [
    'def mc_loop_protected_binds prot pat =',
    'def mc_loop_shadow_binds prot names pat =',
    'mc_loop_protected_binds prot pat || mc_loop_protected_binds names pat',
    'export def rec mc_loop_scalar_operand fname expr =',
    'export def rec mc_loop_arg_safe fname names expr =',
    '| <"e_var" | v> -> v != fname && not (mc_name_in v names)',
    'def mc_loop_collect_app expr =',
    'def rec mc_loop_plan_derived_names plan =',
    'def rec mc_loop_expr_safe_l helpers fname prot names locals is_tail under_site expr =',
    'let rec check_plan plan shadow_names names is_tail under_site site_name site_val =',
    '| <"lets" | lets, next> ->',
    'if mc_name_in bname prot || mc_name_in bname shadow_names then',
    '<"bad" | "loop-shadow">',
    '| <"match" | match_body> ->',
    'if mc_loop_shadow_binds prot shadow_names pat then',
    '| <"branch" | cond, tp, ep> ->',
    '| <"switch" | scrut, arms> ->',
    '| <"call" | callee, extras> ->',
    'if callee == fname then <"bad" | "non-tail-recursion">',
    'else if mc_name_in callee prot || mc_name_in callee names then',
    '<"bad" | "loop-call-shadow">',
    'else if not (mc_plan_call_region_ok helpers site_name site_val',
    'callee extras) then',
    '<"bad" | "loop-call-summary">',
    'let rec go_args xs =',
    'mc_loop_arg_safe fname names a',
    '&& not (mc_loop_refs_any names a)',
    'if go_args extras then <"ok" | false>',
    'else <"bad" | "loop-carried-escape-or-unsafe-arg">',
    '| <"callseq" | callee, extras, bname, rest> ->',
    'else if mc_name_in callee prot || mc_name_in callee names then',
    'else if mc_name_in bname prot || mc_name_in bname names then',
    'mc_loop_expr_safe_l helpers fname prot names locals',
    'is_tail under_site rest',
    '| <"inert" | iexpr> ->',
    '| <"e_var" | v> ->',
    'else if mc_name_in v names then <"bad" | "loop-carried-escape">',
    '| <"e_neg" | _> ->',
    'if mc_loop_arg_safe fname names expr then <"ok" | false>',
    'else if mc_expr_refs_name fname expr then <"bad" | "non-tail-recursion">',
    '| <"e_fork" | _, _> -> <"bad" | "loop-store-or-alloc">',
    '| <"e_fn" | _, _> -> <"bad" | "loop-capture">',
    '| <"e_app" | _, _> ->',
    'if not is_tail then <"bad" | "non-tail-recursion">',
    'else if not under_site then <"bad" | "tail-call-outside-loop-site">',
    'else if list_len args != list_len prot - 1 then <"bad" | "loop-arity">',
    'mc_loop_arg_safe fname names a && go_args rest',
    'if mc_name_in name prot || mc_name_in name names then',
    '<"bad" | "loop-shadow">',
    'else if mc_region_node_expr val',
    '&& mc_named_let_region_ok_helpers helpers name val body then',
    'if not is_tail then <"bad" | "loop-site-not-tail">',
    'if not (leaves_ok leaves) then <"bad" | "loop-site-value-escape">',
    'check_plan plan names names2 is_tail true name val)',
    'export def mc_loop_body_ok_helpers helpers fname params body =',
    'match mc_loop_expr_safe helpers fname prot [] true false body with',
    '| <"ok" | true> -> true',
])
cert_loop_witness = region(cert_src, 'def mc_loop_site_entry_key helpers name val body =',
                           'export def mc_emit_loop_cert_helpers',
                           "cert-loop-witness")
ordered("cert-loop-witness", cert_loop_witness, [
    'def mc_loop_site_entry_key helpers name val body =',
    'mc_named_let_region_ok_helpers helpers name val body then',
    'let plan = mc_named_block_plan name body in',
    '[<"site" | name, mc_expr_key val,',
    'mc_plan_key plan, mc_plan_call_summaries helpers plan>]',
    'export def rec mc_loop_site_keys helpers expr =',
    '| <"e_let" | name, false, [], val, body> ->',
    'list_concat [mc_loop_site_entry_key helpers name val body;',
    'mc_loop_site_keys helpers val;',
    'mc_loop_site_keys helpers body]',
    '| <"e_match" | scrut, arms> ->',
    'list_concat [mc_loop_site_keys helpers scrut; go_arms arms]',
    'def rec mc_site_keys_calls ks =',
    '| <"site" | _, _, _, calls> :: rest ->',
    'list_concat [calls; mc_site_keys_calls rest]',
    'def mc_loop_id_known id =',
    'id == "loop-tail"',
    '|| id == "loop-site"',
    '|| id == "loop-sites"',
    '|| id == "loop-reset"',
    '|| id == "no-loop-carried-escape"',
    '|| id == "loop-nested"',
    '|| id == "callee-summary"',
    'def rec mc_loop_obs_shape_ok obs =',
    'not (mc_obl_has_id id rest)',
    'def mc_loop_tail_witness fname params body =',
    '<"loop-tail" | fname, list_len params, mc_node_key body>',
    'def mc_loop_site_witness fname params body =',
    'def mc_loop_sites_witness_keys fname params keys =',
    'def mc_loop_calls_witness_keys fname params keys =',
    '<"loop-callee-summary" | fname, list_len params,',
    'mc_site_keys_calls keys>',
    'def mc_loop_sites_witness helpers fname params body =',
    'mc_loop_site_keys helpers body)',
    'def mc_loop_reset_witness fname params body =',
    'def mc_loop_carry_witness fname params body =',
    'def mc_loop_obligations helpers fname params body =',
    'let keys = mc_loop_site_keys helpers body in',
    '<"obligation" | "loop-sites",',
    'mc_loop_sites_witness_keys fname params keys>;',
    '<"obligation" | "callee-summary",',
    'mc_loop_calls_witness_keys fname params keys>;',
    '<"obligation" | "loop-reset", mc_loop_reset_witness fname params body>;',
    'def mc_loop_require_site_summaries helpers fname params body obs =',
    'let keys = mc_loop_site_keys helpers body in',
    'mc_loop_sites_witness_keys fname params keys) obs',
    '&& mc_require_obl "callee-summary"',
    'mc_loop_calls_witness_keys fname params keys) obs',
])
cert_loop_verify = region(cert_src, 'export def mc_verify_loop_helpers',
                          'export def mc_verify_loop fname params body cert =',
                          "cert-loop-verify")
ordered("cert-loop-verify", cert_loop_verify, [
    'export def mc_verify_loop_helpers helpers fname params body cert =',
    '| <"loopcert" | <"tail-region" |>, #region, <"claims" | ne, bd>, obs> ->',
    'if ne == true && bd == true',
    '&& mc_loop_body_ok_helpers helpers fname params body',
    '&& mc_loop_obs_shape_ok obs',
    '&& mc_require_obl "loop-tail"',
    '&& mc_require_obl "loop-site"',
    '&& mc_loop_require_site_summaries helpers fname params body obs',
    '&& mc_require_obl "loop-nested"',
    '&& mc_require_obl "loop-reset"',
    '&& mc_require_obl "no-loop-carried-escape"',
    'then #region',
    'else #gc',
])
aot_loop_wire = region(aot_src, 'def rec ptype_names ps =',
                       'let raw_bytes = total_slots * 8 in',
                       "aot-loop-cert-wire")
ordered("aot-loop-cert-wire", aot_loop_wire, [
    'def rec ptype_names ps =',
    'def mem_loop_reset_ok helpers name params body =',
    'let lcert = mc_emit_loop_cert_helpers helpers name params body in',
    'mc_verify_loop_helpers helpers name params body lcert == #region',
    'let pnames = ptype_names ptypes in',
    'let helpers = named_helpers consts in',
    'let loop_reset_ok = mem_loop_reset_ok helpers name pnames body in',
    'let loop_base_slot = arity in',
    'let body_start = if loop_reset_ok then arity + 1 else arity in',
    'let consts_emit =',
    'map_put "$aot_loop_reset" <"active" | loop_base_slot> consts',
    'let total_slots = expr_max_slots body_start body in',
])
aot_loop_save = region(aot_src, 'let prolog = list_concat [',
                       'let body_coerced = emit_coerce bty rty fb_lbl body_rev in',
                       "aot-loop-save")
ordered("aot-loop-save", aot_loop_save, [
    '[x_label loop_lbl];',
    '(if loop_reset_ok then',
    '[x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'else [])',
    'let ctx = <name, fn_id, <0, rty>, fn_ids, sigs, std_map, lit_tbl, consts_emit, fb_lbl, loop_lbl> in',
    'let <body_rev, _, bty> = emit_expr ctx env0 [] body_start true body [] 0 in',
])
aot_loop_backedge = region(aot_src,
                           'consts, fb_lbl, loop_lbl> = ctx in',
                           'let callee_lbl = "_aot_fn_" ++ int_to_bytes callee_id in',
                           "aot-loop-backedge")
ordered("aot-loop-backedge", aot_loop_backedge, [
    'if is_tail && fname == tail_name then',
    'let a_pop = pop_slots (arity - 1) a_p in',
    'let a_reset =',
    'match kv_get "$aot_loop_reset" consts with',
    '| <"some" | <"active" | bslot>> ->',
    'rev_prepend [',
    'x_load_disp rcx rbp (slot_disp bslot);',
    'x_store_disp r15 vm_off_top rcx',
    '] a_pop',
    '| _ -> a_pop',
    'let <a_gc, l2> = emit_safepoint_gc cur_id env a_reset l1 in',
    '<rev_prepend [x_sub_ri r12 1; x_jle fb_lbl; x_jmp loop_lbl] a_gc, l2, rty>',
])
cert_local_handle = region(cert_src,
                           'export def rec mc_local_outer_scan lname expr =',
                           'export def mc_local_loop_ok_helpers',
                           "cert-local-handle")
ordered("cert-local-handle", cert_local_handle, [
    'export def rec mc_local_outer_scan lname expr =',
    'let rec combine a b =',
    'let rec scan_list xs =',
    '| <"e_var" | v> ->',
    'if v == lname then <"bad" | "loop-handle-escape">',
    '| <"e_app" | f, a> ->',
    '| <"call" | callee, args> ->',
    'if callee == lname then',
    '| <"ok" | _> -> <"ok" | true>',
    '| <"e_fn" | params, body> ->',
    'if mc_params_bind_name lname params then',
    '<"bad" | "loop-handle-shadow">',
    'else if mc_expr_refs_name lname body then',
    '<"bad" | "loop-handle-capture">',
    '| <"e_let" | bname, _, params, val, body> ->',
    'else if list_len params > 0 && mc_expr_refs_name lname val then',
    '| <"e_let_pat" | pat, val, body> ->',
    'if mc_pat_binds_name lname pat then',
    '| <"e_let_try" | binder, val, body> ->',
    '| <"e_match" | scrut, arms> ->',
    'if mc_pat_binds_name lname pat then',
    '<"bad" | "loop-handle-shadow">',
    'go arms',
    'export def mc_local_loop_outer_ok lname outer =',
    'match mc_local_outer_scan lname outer with',
    '| <"ok" | true> -> true',
    '| _ -> false',
])
cert_local_chooser = region(cert_src,
                            'export def mc_local_loop_ok_helpers',
                            '-- ── Deterministic AST witnesses',
                            "cert-local-check")
ordered("cert-local-check", cert_local_chooser, [
    'export def mc_local_loop_ok_helpers helpers fname params fbody outer =',
    'mc_loop_body_ok_helpers helpers fname params fbody',
    '&& mc_local_loop_outer_ok fname outer',
])
cert_local_witness = region(cert_src, 'def mc_local_loop_id_known id =',
                            'export def mc_local_loop_cert_with_obs cert obs =',
                            "cert-local-witness")
ordered("cert-local-witness", cert_local_witness, [
    'def mc_local_loop_id_known id =',
    '|| id == "callee-summary"',
    '|| id == "loop-handle"',
    'def rec mc_local_loop_obs_shape_ok obs =',
    'not (mc_obl_has_id id rest)',
    'def mc_local_loop_tail_witness fname params fbody outer =',
    'def mc_local_loop_site_witness fname params fbody outer =',
    'def mc_local_loop_sites_witness_keys fname params keys =',
    'def mc_local_loop_calls_witness_keys fname params keys =',
    'mc_site_keys_calls keys>',
    'def mc_local_loop_sites_witness helpers fname params fbody outer =',
    'mc_loop_site_keys helpers fbody)',
    'def mc_local_loop_reset_witness fname params fbody outer =',
    'def mc_local_loop_carry_witness fname params fbody outer =',
    'def mc_local_loop_handle_witness fname params fbody outer =',
    'def mc_local_loop_obligations helpers fname params fbody outer =',
    'let keys = mc_loop_site_keys helpers fbody in',
    '<"obligation" | "loop-sites",',
    'mc_local_loop_sites_witness_keys fname params keys>;',
    '<"obligation" | "callee-summary",',
    'mc_local_loop_calls_witness_keys fname params keys>;',
    '<"obligation" | "loop-reset",',
    '<"obligation" | "loop-handle",',
    'def mc_local_loop_require_site_summaries helpers fname params fbody outer obs =',
    'let keys = mc_loop_site_keys helpers fbody in',
    'mc_local_loop_sites_witness_keys fname params keys) obs',
    '&& mc_require_obl "callee-summary"',
    'mc_local_loop_calls_witness_keys fname params keys) obs',
])
cert_local_verify = region(cert_src, 'export def mc_verify_local_loop_helpers',
                           'export def mc_verify_local_loop fname params fbody outer cert =',
                           "cert-local-verify")
ordered("cert-local-verify", cert_local_verify, [
    'export def mc_verify_local_loop_helpers helpers fname params fbody outer cert =',
    '| <"loopcert" | <"local-tail-region" |>, #region,',
    'if ne == true && bd == true',
    '&& mc_local_loop_ok_helpers helpers fname params fbody outer',
    '&& mc_local_loop_obs_shape_ok obs',
    '&& mc_require_obl "loop-tail"',
    '&& mc_require_obl "loop-site"',
    '&& mc_local_loop_require_site_summaries helpers fname params fbody outer obs',
    '&& mc_require_obl "loop-nested"',
    '&& mc_require_obl "loop-reset"',
    '&& mc_require_obl "no-loop-carried-escape"',
    '&& mc_require_obl "loop-handle"',
    'then #region',
    'else #gc',
])
aot_local_chooser = region(aot_src, 'def mem_local_loop_reset_ok helpers is_rec name params val body =',
                           'def emit_scalar_direct', "aot-local-check")
ordered("aot-local-check", aot_local_chooser, [
    'def mem_local_loop_reset_ok helpers is_rec name params val body =',
    'if not is_rec then false',
    'let lcert = mc_emit_local_loop_cert_helpers helpers name params val body in',
    'mc_verify_local_loop_helpers helpers name params val body lcert == #region',
])
aot_local_slots = region(aot_src, 'def rec expr_max_slots cur expr =',
                         '| <"e_match" | <"e_leaf" |>, arms> -> arms_max_slots expr_max_slots cur arms',
                         "aot-local-slots")
ordered("aot-local-slots", aot_local_slots, [
    '| <"e_let" | _, _, params, val, body> ->',
    'let after_val = expr_max_slots (cur + k + 1) val in',
    'expr_max_slots after_val body',
])
aot_local_save = region(aot_src, '| <"e_let" | name, is_rec, params, val, body> ->',
                        '| <"e_let_pat" | pat, val, body> ->', "aot-local-save")
ordered("aot-local-save", aot_local_save, [
    'let lptypes = infer_local_fn_ptypes std_map params val in',
    'let k = list_len lptypes in',
    'let base_slot = next_slot in',
    'let helpers = named_helpers consts in',
    'let loop_reset_ok = mem_local_loop_reset_ok helpers is_rec name params val body in',
    'let loop_base_slot = base_slot + k in',
    'let val_start = if loop_reset_ok then loop_base_slot + 1 else base_slot + k in',
    'let after_val_slot = expr_max_slots val_start val in',
    'let lreset =',
    'if loop_reset_ok then <"active" | loop_base_slot> else <"inactive" |>',
    'let lfn_entry = <"lfn" | base_slot, lptypes, lrty, entry_lbl, lloop_lbl, lreset> in',
    'let prolog_items =',
    'if loop_reset_ok then',
    '[x_jmp after_lbl; x_label entry_lbl; x_sub_ri rsp 8; x_label lloop_lbl;',
    'x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'let a0 = rev_prepend prolog_items acc in',
    'let <a_val, l1, tv> = emit_expr lctx lenv lfns2 val_start true val a0 (lid + 3) in',
    'let a_after = rev_prepend [x_add_ri rsp 8; x_ret; x_label after_lbl] a_valc in',
    'emit_expr ctx env lfns2 after_val_slot is_tail body a_after l1',
])
aot_local_reset = region(aot_src, 'def apply_local_loop_reset lreset acc =',
                         'def emit_call emit_e', "aot-local-reset-helper")
ordered("aot-local-reset-helper", aot_local_reset, [
    'def apply_local_loop_reset lreset acc =',
    'match lreset with',
    '| <"active" | bslot> ->',
    'rev_prepend [',
    'x_load_disp rcx rbp (slot_disp bslot);',
    'x_store_disp r15 vm_off_top rcx',
    '] acc',
    '| _ -> acc',
])
aot_local_backedge = region(aot_src,
                            '| <"some" | <"lfn" | base_slot, lptypes, rty, entry_lbl, lloop_lbl, lreset>> ->',
                            '-- Non-tail call to local fn:',
                            "aot-local-backedge")
ordered("aot-local-backedge", aot_local_backedge, [
    'if is_tail && fname == tail_name then',
    'let a_pop = pop_slots (arity - 1) a_p in',
    'let a_reset = apply_local_loop_reset lreset a_pop in',
    'let <a_gc, l2> = emit_safepoint_gc cur_id env a_reset l1 in',
    '<rev_prepend [x_sub_ri r12 1; x_jle fb_lbl; x_jmp lloop_lbl] a_gc, l2, rty>',
])
cert_multisite_shadow = region(cert_src,
                               'def mc_loop_shadow_binds prot names pat =',
                               'export def rec mc_loop_scalar_operand fname expr =',
                               "cert-multisite-shadow")
ordered("cert-multisite-shadow", cert_multisite_shadow, [
    'def mc_loop_shadow_binds prot names pat =',
    'mc_loop_protected_binds prot pat || mc_loop_protected_binds names pat',
])
cert_multisite_cross = region(cert_src,
                              'def rec mc_loop_expr_safe_l helpers fname prot names locals is_tail under_site expr =',
                              'export def mc_loop_body_ok_helpers',
                              "cert-multisite-cross")
ordered("cert-multisite-cross", cert_multisite_cross, [
    'def rec mc_loop_expr_safe_l helpers fname prot names locals is_tail under_site expr =',
    'let rec check_plan plan shadow_names names is_tail under_site site_name site_val =',
    'if mc_name_in bname prot || mc_name_in bname shadow_names then',
    'if mc_loop_shadow_binds prot shadow_names pat then',
    'if mc_loop_shadow_binds prot shadow_names pat then',
    'mc_loop_arg_safe fname names a',
    'if mc_name_in name prot || mc_name_in name names then',
    'check_plan plan names names2 is_tail true name val)',
    'if mc_loop_shadow_binds prot names pat then',
])
ordered("aot-multisite-shared-top-reset", aot_loop_save, [
    '[x_label loop_lbl];',
    '(if loop_reset_ok then',
    '[x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'let <body_rev, _, bty> = emit_expr ctx env0 [] body_start true body [] 0 in',
])
ordered("aot-multisite-shared-local-reset", aot_local_save, [
    'let loop_base_slot = base_slot + k in',
    'let val_start = if loop_reset_ok then loop_base_slot + 1 else base_slot + k in',
    'let lfn_entry = <"lfn" | base_slot, lptypes, lrty, entry_lbl, lloop_lbl, lreset> in',
    'let prolog_items =',
    'if loop_reset_ok then',
    '[x_jmp after_lbl; x_label entry_lbl; x_sub_ri rsp 8; x_label lloop_lbl;',
    'x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'let <a_val, l1, tv> = emit_expr lctx lenv lfns2 val_start true val a0 (lid + 3) in',
])
cert_nested_analysis = region(cert_src,
    'def mc_loop_refs_any names expr =',
    'export def mc_loop_body_ok_helpers',
    "cert-nested-loop-analysis")
ordered("cert-nested-loop-analysis", cert_nested_analysis, [
    'def mc_loop_refs_any names expr =',
    'def mc_loop_params_forbid names ps =',
    'export def rec mc_loop_no_shadow names expr =',
    'def rec mc_loop_expr_safe_l helpers fname prot names locals is_tail under_site expr =',
    'else if mc_name_in callee locals then',
    'if go_args args then <"ok" | false>',
    'if not is_rec || list_len params == 0 then',
    'else if mc_name_in name prot || mc_name_in name names then',
    'else if mc_loop_params_forbid prot params',
    'mc_local_loop_outer_ok name body',
    'else if mc_loop_refs_any (fname :: names) val then',
    'else if not (mc_loop_no_shadow prot val)',
    'mc_loop_expr_safe_l helpers fname prot names (name :: locals)',
    'is_tail under_site body',
    'export def mc_loop_expr_safe helpers fname prot names is_tail under_site expr =',
    'mc_loop_expr_safe_l helpers fname prot names [] is_tail under_site expr',
])
cert_nested_witness = region(cert_src,
    'def mc_loop_nested_entry_key helpers name params val body =',
    'export def mc_emit_loop_cert_helpers',
    "cert-nested-witness")
ordered("cert-nested-witness", cert_nested_witness, [
    'def mc_loop_nested_entry_key helpers name params val body =',
    'mc_local_loop_ok_helpers helpers name params val body then',
    'export def rec mc_loop_nested_keys helpers expr =',
    '| <"e_let" | name, true, params, val, body> ->',
    'mc_loop_nested_entry_key helpers name params val body;',
    '|| id == "loop-nested"',
    'def mc_loop_nested_witness helpers fname params body =',
    '<"loop-nested" | fname, list_len params,',
    '<"obligation" | "loop-nested",',
    'mc_loop_nested_witness helpers fname params body>;',
])
cert_nested_verify = region(cert_src,
    'export def mc_verify_loop_helpers',
    'export def mc_verify_loop fname params body cert =',
    "cert-nested-verify")
ordered("cert-nested-verify", cert_nested_verify, [
    'export def mc_verify_loop_helpers helpers fname params body cert =',
    '&& mc_require_obl "loop-nested"',
    'mc_loop_nested_witness helpers fname params body) obs',
])
cert_nested_local_witness = region(cert_src,
    'def mc_local_loop_nested_witness helpers fname params fbody outer =',
    'def mc_local_loop_reset_witness fname params fbody outer =',
    "cert-nested-local-witness")
ordered("cert-nested-local-witness", cert_nested_local_witness, [
    'def mc_local_loop_nested_witness helpers fname params fbody outer =',
    '<"local-loop-nested" | fname, list_len params,',
    'mc_loop_nested_keys helpers fbody>',
])
cert_nested_local_verify = region(cert_src,
    'export def mc_verify_local_loop_helpers',
    'export def mc_verify_local_loop fname params fbody outer cert =',
    "cert-nested-local-verify")
ordered("cert-nested-local-verify", cert_nested_local_verify, [
    'export def mc_verify_local_loop_helpers helpers fname params fbody outer cert =',
    '&& mc_local_loop_obs_shape_ok obs',
    '&& mc_require_obl "loop-nested"',
    '&& mc_require_obl "loop-handle"',
])
aot_nested_levels = region(aot_src, 'def apply_local_loop_reset lreset acc =',
    'def emit_call emit_e', "aot-nested-level-reset")
ordered("aot-nested-level-reset", aot_nested_levels, [
    'def apply_local_loop_reset lreset acc =',
    '| <"active" | bslot> ->',
    'x_load_disp rcx rbp (slot_disp bslot);',
    'x_store_disp r15 vm_off_top rcx',
])
ordered("aot-nested-per-level-slots", aot_local_save, [
    'let helpers = named_helpers consts in',
    'let loop_reset_ok = mem_local_loop_reset_ok helpers is_rec name params val body in',
    'let loop_base_slot = base_slot + k in',
    'let lreset =',
    'if loop_reset_ok then <"active" | loop_base_slot> else <"inactive" |>',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'let <a_val, l1, tv> = emit_expr lctx lenv lfns2 val_start true val a0 (lid + 3) in',
    'emit_expr ctx env lfns2 after_val_slot is_tail body a_after l1',
])
ordered("aot-nested-outer-reset-preserved", aot_loop_save, [
    '[x_label loop_lbl];',
    'x_load_disp rax r15 vm_off_top;',
    'x_store_disp rbp (slot_disp loop_base_slot) rax]',
    'let <body_rev, _, bty> = emit_expr ctx env0 [] body_start true body [] 0 in',
])
aot_hint_local = region(aot_src,
    'def rec collect_hints_expr std_map expr hints =',
    'def build_param_types_raw std_map params body =',
    "aot-local-hint-propagation")
ordered("aot-local-hint-propagation", aot_hint_local, [
    '| <"e_let" | name, _, params, val, body> ->',
    'let lh = collect_hints_expr std_map val [] in',
    'let rec param_types ps acc =',
    'let lptypes = param_types params [] in',
    'let lfns_hint = map_put name (<"sig" | lptypes, #tree>) [] in',
    'let h2 = propagate_call_hints lfns_hint body h1 in',
    'collect_hints_expr std_map body h2',
])
ordered("aot-local-return-wire", aot_local_save, [
    'let lptypes = infer_local_fn_ptypes std_map params val in',
    'let lenv = bind_lps lptypes 0 env in',
    'let lrty_env = extend_env_ptypes lptypes [] in',
    'let lrty =',
    'match check_expr consts std_map lrty_env',
    '(map_put name (<"sig" | lptypes, #int>) []) sigs val with',
    '| <"ok" | #int> -> #int',
    '(match check_expr consts std_map lrty_env',
    '(map_put name (<"sig" | lptypes, #bool>) []) sigs val with',
    '| <"ok" | #bool> -> #bool',
    '| _ -> #tree)',
    'let lreset =',
])
print(f"memory refinement checks passed (checks={checks})")
