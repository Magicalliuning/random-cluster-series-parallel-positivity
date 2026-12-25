#!/usr/bin/env python3
"""
GRAND CHECK:
1. Check entrywise T_P^T K_xc >= K_xc, T_L^T K_xc >= q K_xc, T_R^T K_xc >= q K_xc
   on the FULL 91x91 Cross-Pair kernel K_xc!
2. Print the exact nonzero entries of T_P^T K_sp - K_sp and T_L^T K_sp - q K_sp!
3. Check the 7 base 4-block / 3-block families (PP, PS-same, PS-cross, SS-same, SS-cross, CaseC-P, CaseC-S)
   for:
     - M_P monotonicity on each K_i!
     - Dual-cone closure under (M_P, M_L, M_R) on ALL 4 blocks K_a, K_b, K_c, K_d simultaneously!
   (Wait: using Theorem B.3, i.e., A(K_i) >= 0, for EACH K_i independently!!)
"""
from __future__ import annotations
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import apply_transpose
from test_2mark_sp import build_sp_pair_op, build_sp_kernel_matrix, compose_1mark_to_sp, glue_sp_bilinear
from check_tubes_and_xc import (
    XC_STATES, XC_IDX, XC_BLOCKS, XC_PAIRS, XC_PAIR_IDX,
    xc_join_st, xc_forget, xc_side_glue, xc_compose_1m, xc_glue, xc_from_single_1mark,
)


def build_xc_kernel_and_ops():
    # K_xc[i][j] (91 x 91)
    # Only compute nonzero entries in dict form for blazing speed!
    K: Dict[Tuple[int, int], Poly] = {}
    for i, (r1, b1) in enumerate(XC_PAIRS):
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for j, (r2, b2) in enumerate(XC_PAIRS):
            oris2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            terms: Dict[int, int] = {}
            for or1, ob1 in oris1:
                for or2, ob2 in oris2:
                    xr, yr, er = xc_side_glue(or1, or2)
                    xb, yb, eb = xc_side_glue(ob1, ob2)
                    if xr != xb and yr != yb:
                        e = er + eb
                        terms[e] = terms.get(e, 0) + (1 if xr == yr else -1)
            if terms:
                mx = max(terms)
                p = p_trim([terms.get(e, 0) // 2 for e in range(mx + 1)])
                if p:
                    K[(i, j)] = p

    # Build sparse op TP, TL, TR as src -> list of (dst, qs, coeff)
    def build_op(mode: str):
        op: List[List[Tuple[int, int, int]]] = [[] for _ in range(91)]
        for i, (r, b) in enumerate(XC_PAIRS):
            oris = [(r, b)] if r == b else [(r, b), (b, r)]
            d: Dict[Tuple[int, int], int] = {}
            for or_, ob in oris:
                if mode == "P":
                    steps = [(*xc_join_st(or_), ob, 0), (or_, 0, *xc_join_st(ob))]
                else:
                    side = 1 if mode == "L" else 2
                    steps = [(*xc_forget(or_, side), ob, 0), (or_, 0, *xc_forget(ob, side))]
                for nr, er, nb, eb in steps:
                    if nr <= nb:
                        dst = XC_PAIR_IDX[(nr, nb)]
                        d[(dst, er + eb)] = d.get((dst, er + eb), 0) + 1
            op[i] = [(dst, qs, c) for (dst, qs), c in d.items()]
        return op

    return K, build_op("P"), build_op("L"), build_op("R")


def check_xc_tube_monotonicity():
    K, TP, TL, TR = build_xc_kernel_and_ops()
    print(f"Cross-pair kernel K_xc: {len(K)} nonzero entries (out of {91*91})")
    for name, op, qs_base in [("TP^T K_xc - K_xc", TP, 0), ("TL^T K_xc - q*K_xc", TL, 1), ("TR^T K_xc - q*K_xc", TR, 1)]:
        # Compute (op^T K)[src, j] = sum_{(dst, qs, c) in op[src]} c * q^qs * K[dst, j]
        # Group K by dst for speed
        K_by_row: Dict[int, List[Tuple[int, Poly]]] = {}
        for (i, j), p in K.items():
            K_by_row.setdefault(i, []).append((j, p))
        neg = []
        pos_nz = 0
        for src in range(91):
            acc: Dict[int, Poly] = {}
            for dst, qs, c in op[src]:
                for j, p in K_by_row.get(dst, ()):
                    acc[j] = p_add(acc.get(j, ()), p_mul_q(p, qs), c)
            for j, p in K_by_row.get(src, ()):
                acc[j] = p_add(acc.get(j, ()), p_mul_q(p, qs_base), -1)
            for j, p in acc.items():
                if not p:
                    continue
                if p_is_nonneg(p):
                    pos_nz += 1
                else:
                    neg.append((XC_PAIRS[src], XC_PAIRS[j], p_str(p)))
        print(f"  {name}: nonneg={len(neg)==0}, pos_nz={pos_nz}, neg_entries={len(neg)}")
        for x in neg[:8]:
            print(f"    {x[0]}({XC_STATES[x[0][0]]},{XC_STATES[x[0][1]]}) x {x[1]}({XC_STATES[x[1][0]]},{XC_STATES[x[1][1]]}): {x[2]}")


def check_4block_monotonicity():
    """
    Build the EXACT 4-linear tensor T[i_a, i_b, i_c, i_d] (over 15^4 = 50625 tuples, sparse!)
    for each of the 5 4-mark topologies:
      1. PP:       P(K_a, K_b, K_c, K_d)
      2. PS_same:  P(K_a, K_b) U S(K_c, K_d)
      3. PS_cross: P(K_a, K_c) U S(K_b, K_d)
      4. SS_same:  S(K_a, K_b) U S(K_c, K_d)
      5. SS_cross: S(K_a, K_c) U S(K_b, K_d)
    And the 2 3-mark (Case C: c=a) topologies:
      6. CC_P:     P(K_a, K_b, K_d)
      7. CC_S:     K_a U S(K_b, K_d)
    WAIT: Even simpler! Check M_P^T, M_L^T, M_R^T on each slot K_i via the 15x15 Same-pair
    and 91x91 Cross-pair kernels directly!
    For any 2-mark block composed as P(K1, K2) or S(K1, K2), let's test whether
      P(M_P(K1), K2) U w  -  P(K1, K2) U w  is nonnegative (and same for S, L, R)!
    """
    MP = build_op_P()
    ML = build_op_extend("s")
    MR = build_op_extend("t")
    v0 = base_v0()
    # Check 1-mark -> Same-pair tensor for P(K1, K2) and S(K1, K2) under M_P, M_L, M_R on K1!
    print("\n=== Checking M_P, M_L, M_R on K1 inside P(K1, K2) and S(K1, K2) against Same-pair K! ===")
    # Represent a single K1 state as unit vector e_i in Z[q]^15
    e = [[(1,) if j == i else () for j in range(15)] for i in range(15)]
    # Check if for a fixed w in {P(K3, K4), S(K3, K4)}, the induced 15-dim functional on K1
    # closes in (v, A)!!
    import random
    rng = random.Random(101)
    def rand_1m(ml=4):
        v = v0
        for _ in range(rng.randint(0, ml)):
            v = apply_op(rng.choice([MP, ML, MR]), v)
        return v

    # Check if P(M_X(K1), K2) - alpha * P(K1, K2) is even simpler on K_sp and K_xc!
    # First test: for PP, PS_same, PS_cross, SS_same, SS_cross, CC_P, CC_S,
    # check if replacing K1 by M_P(K1), M_L(K1), M_R(K1) gives >= 0, >= q, >= q?!
    for kind in ["P", "S"]:
        for op_name, op, qsh in [("MP", MP, 0), ("ML", ML, 1), ("MR", MR, 1)]:
            bad_sp = 0
            bad_xc = 0
            for _ in range(40):
                k1, k2, k3, k4 = rand_1m(3), rand_1m(3), rand_1m(3), rand_1m(3)
                k1x = apply_op(op, k1)
                kw = rng.choice(["P", "S"])
                u = compose_1mark_to_sp(k1, k2, kind)
                ux = compose_1mark_to_sp(k1x, k2, kind)
                w = compose_1mark_to_sp(k3, k4, kw)
                if not p_is_nonneg(p_add(glue_sp_bilinear(ux, w), p_mul_q(glue_sp_bilinear(u, w), qsh), -1)):
                    bad_sp += 1
                u_xc = xc_compose_1m(k1, k2, kind)
                ux_xc = xc_compose_1m(k1x, k2, kind)
                w_xc = xc_compose_1m(k3, k4, kw)
                if not p_is_nonneg(p_add(xc_glue(ux_xc, w_xc), p_mul_q(xc_glue(u_xc, w_xc), qsh), -1)):
                    bad_xc += 1
            print(f"  {kind}(K1,K2) op={op_name} (vs q^{qsh}): bad_sp={bad_sp}/40, bad_xc={bad_xc}/40")


def main():
    check_xc_tube_monotonicity()
    check_4block_monotonicity()


if __name__ == "__main__":
    main()