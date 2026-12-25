#!/usr/bin/env python3
"""
1. Check FULL 15^4 Same-Pair tensors PP, PS, SS in the (v, A)^4 basis!
   (Wait: compute via exact 1-step decomposition so it runs in < 1 second!)
2. Check Cross-Pair 4-block (PP, PS, SS) and Case C (P, S) in (v, A)^4 / (v, A)^3 basis!
3. Check if Case C (a,b; a,d) has ANY counterexample among general 5..10v graphs (K_{3,3}, Cube, Petersen, etc.)!
"""
from __future__ import annotations
import random
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import apply_transpose
from test_2mark_sp import compose_1mark_to_sp, glue_sp_bilinear, build_sp_kernel_matrix
from check_tubes_and_xc import xc_compose_1m, xc_glue, xc_from_single_1mark


def basis_vA(j: int) -> List[Poly]:
    v = [() for _ in range(15)]
    v[j] = (1,)
    if j in (PAIR_IDX[(1, 2)], PAIR_IDX[(1, 3)], PAIR_IDX[(2, 3)]):
        v[PAIR_IDX[(0, 4)]] = (1,)
    return v


def check_full_same_pair_tensor():
    print("=== Checking FULL 15^4 Same-Pair tensors in (v, A)^4 basis ===")
    K = build_sp_kernel_matrix()
    # Precompute u[i, j] = P(b_i, b_j) and S(b_i, b_j) as 15-dim Poly vectors!
    u_mats = {}
    for kind in ["P", "S"]:
        M = []
        for i in range(15):
            bi = basis_vA(i)
            row = []
            for j in range(15):
                bj = basis_vA(j)
                row.append(compose_1mark_to_sp(bi, bj, kind))
            M.append(row)
        u_mats[kind] = M

    # Multiply u_L by K first: Ku_L[i, j] = K * u_L[i, j] (15-dim Poly vector!)
    def mat_K_vec(u):
        out = [()] * 15
        for a in range(15):
            acc = ()
            for b in range(15):
                if K[a][b] and u[b]:
                    acc = p_add(acc, p_mul(K[a][b], u[b]))
            out[a] = acc
        return out

    Ku = {}
    for kind in ["P", "S"]:
        Ku[kind] = [[mat_K_vec(u_mats[kind][i][j]) for j in range(15)] for i in range(15)]

    # Check ALL 15^4 entries for PP, PS, SS!
    # Filter to nonzero u_L[i,j] and u_R[k,l] first!
    for shp, kl, kr in [("SS", "S", "S"), ("PS", "P", "S"), ("PP", "P", "P")]:
        nz_L = [(i, j, Ku[kl][i][j]) for i in range(15) for j in range(15) if any(Ku[kl][i][j])]
        nz_R = [(k, l, u_mats[kr][k][l]) for k in range(15) for l in range(15) if any(u_mats[kr][k][l])]
        neg_cnt = 0
        pos_cnt = 0
        neg_samples = []
        # Also note which indices have negative values!
        neg_indices_L = set()
        for i, j, kv in nz_L:
            nz_a = [(a, kv[a]) for a in range(15) if kv[a]]
            for k, l, rv in nz_R:
                acc = ()
                for a, p1 in nz_a:
                    p2 = rv[a]
                    if p2:
                        acc = p_add(acc, p_mul(p1, p2))
                if not acc:
                    continue
                if p_is_nonneg(acc):
                    pos_cnt += 1
                else:
                    neg_cnt += 1
                    neg_indices_L.add((PAIRS[i], PAIRS[j], PAIRS[k], PAIRS[l]))
                    if len(neg_samples) < 12:
                        neg_samples.append((PAIRS[i], PAIRS[j], PAIRS[k], PAIRS[l], p_str(acc)))
        print(f"  {shp} (nz_L={len(nz_L)}, nz_R={len(nz_R)}): pos_nz={pos_cnt}, neg={neg_cnt}")
        for s in neg_samples:
            print(f"    {s[0]}, {s[1]} | {s[2]}, {s[3]} : {s[4]}")


def check_full_cross_pair_and_cc_tensor():
    print("\n=== Checking FULL 15^3 Case C (P & S) and 15^4 Cross-Pair (PP, PS, SS) samples ===")
    MP = build_op_P(); ML = build_op_extend("s"); MR = build_op_extend("t"); v0 = base_v0()
    # Case C:
    #   CC_P: P(K_a, K_b, K_d) = K_a U P(K_b, K_d)
    #   CC_S: K_a U S(K_b, K_d)
    # First check ALL 15^3 entries of CC_P and CC_S in (v, A)^3!
    u_xc = {}
    for kind in ["P", "S"]:
        M = []
        for i in range(15):
            bi = basis_vA(i)
            row = []
            for j in range(15):
                bj = basis_vA(j)
                row.append(xc_compose_1m(bi, bj, kind))
            M.append(row)
        u_xc[kind] = M

    # Build sparse K_xc dict
    from prove_tubes_and_4block import build_xc_kernel_and_ops
    K_xc, _, _, _ = build_xc_kernel_and_ops()
    K_xc_row: Dict[int, List[Tuple[int, Poly]]] = {}
    for (r, c), p in K_xc.items():
        K_xc_row.setdefault(r, []).append((c, p))

    def mat_Kxc(vec):
        out: Dict[int, Poly] = {}
        for r, pr in enumerate(vec):
            if not pr: continue
            # symmetric
        # Actually compute out[r] = sum_c K_xc[r,c] * vec[c]
        acc: Dict[int, Poly] = {}
        for c, pc in enumerate(vec):
            if not pc: continue
            for r, p_rc in K_xc_row.get(c, ()):
                # K_xc is symmetric!
                acc[r] = p_add(acc.get(r, ()), p_mul(p_rc, pc))
        return acc

    # Case C: ua = xc_from_single_1mark(basis_vA(i))
    ua_list = [xc_from_single_1mark(basis_vA(i)) for i in range(15)]
    Kua = [mat_Kxc(ua) for ua in ua_list]
    for shp, kind in [("CC_P", "P"), ("CC_S", "S")]:
        neg_cnt = 0; pos_cnt = 0; samples = []
        for i in range(15):
            ku = Kua[i]
            if not ku: continue
            for j in range(15):
                for k in range(15):
                    rv = u_xc[kind][j][k]
                    acc = ()
                    for r, p1 in ku.items():
                        p2 = rv[r]
                        if p2:
                            acc = p_add(acc, p_mul(p1, p2))
                    if not acc: continue
                    if p_is_nonneg(acc):
                        pos_cnt += 1
                    else:
                        neg_cnt += 1
                        if len(samples) < 10:
                            samples.append((PAIRS[i], PAIRS[j], PAIRS[k], p_str(acc)))
        print(f"  {shp} (15^3 = 3375 entries in (v,A)^3): pos_nz={pos_cnt}, neg={neg_cnt}")
        for s in samples:
            print(f"    a={s[0]}, b={s[1]}, d={s[2]} : {s[3]}")


def test_case_c_general_graphs():
    print("\n=== Testing Case C (a,b; a,d) on non-SP graphs ===")
    def bf_DH(n, edges, marks):
        a, b, c, d = marks
        m = len(edges); out = {}
        def ev(mask):
            par = list(range(n))
            def find(x):
                while par[x] != x: par[x] = par[par[x]]; x = par[x]
                return x
            k = n
            for i in range(m):
                if (mask >> i) & 1:
                    ru, rv = find(edges[i][0]), find(edges[i][1])
                    if ru != rv: par[ru] = rv; k -= 1
            return k, int(find(a)==find(b)), int(find(c)==find(d))
        full = (1 << m) - 1
        for rm in range(1, 1 << m, 2):
            kr, xr, yr = ev(rm); kb, xb, yb = ev(full ^ rm)
            if xr != xb and yr != yb:
                e = kr + kb; out[e] = out.get(e, 0) + (1 if xr == yr else -1)
        return () if not out else p_trim([out.get(e, 0) for e in range(max(out) + 1)])

    # K_{3,3}
    k33 = [(i, 3+j) for i in range(3) for j in range(3)]
    for mk in [(0,1,0,2), (0,3,0,4), (0,1,0,3)]:
        p = bf_DH(6, k33, mk)
        print(f"  K33 {mk}: nonneg={p_is_nonneg(p)} {p_str(p)}")
    # Q3 (cube, 8v12e)
    q3 = [(i, i ^ (1<<b)) for i in range(8) for b in range(3) if i < (i ^ (1<<b))]
    for mk in [(0,7,0,3), (0,7,0,1), (0,3,0,5), (0,3,0,6)]:
        p = bf_DH(8, q3, mk)
        print(f"  Q3  {mk}: nonneg={p_is_nonneg(p)} {p_str(p)}")
    # Petersen (10v15e)
    pet = [(i,(i+1)%5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)] + [(i,5+i) for i in range(5)]
    for mk in [(0,2,0,3), (0,1,0,7), (0,6,0,7)]:
        p = bf_DH(10, pet, mk)
        print(f"  Pet {mk}: nonneg={p_is_nonneg(p)} {p_str(p)}")


if __name__ == "__main__":
    check_full_same_pair_tensor()
    check_full_cross_pair_and_cc_tensor()
    test_case_c_general_graphs()