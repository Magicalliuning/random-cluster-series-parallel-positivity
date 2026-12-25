#!/usr/bin/env python3
"""
Inspect the miracle 4-coordinate same-pair form (x, y, z, t, d = x - y)
under P(K1, K2), S(K1, K2), T_P, T_L!
AND check the exact positivity of d, x, y, and the Cross-pair / Case C bilinear forms!
"""
from __future__ import annotations
import random
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from test_2mark_sp import (
    SP_NAMES, SP_BLOCKS, build_sp_pair_op, compose_1mark_to_sp,
    glue_sp_bilinear, build_sp_kernel_matrix,
)


def xyzt(u: List[Poly]):
    x = p_add(u[PAIR_IDX[(0, 4)]], u[PAIR_IDX[(1, 3)]], -1)
    y = u[PAIR_IDX[(1, 2)]]
    z = p_add(p_add(u[PAIR_IDX[(0, 2)]], u[PAIR_IDX[(2, 2)]]),
              p_add(u[PAIR_IDX[(2, 3)]], u[PAIR_IDX[(2, 4)]]))
    t = u[PAIR_IDX[(2, 4)]]
    d = p_add(x, y, -1)
    return x, y, z, t, d


def main():
    MP = build_op_P()
    ML = build_op_extend("s")
    MR = build_op_extend("t")
    v0 = base_v0()
    TP = build_sp_pair_op("P")
    TL = build_sp_pair_op("L")

    # Verify our EXACT closed-form identity for glue_sp_bilinear!
    rng = random.Random(123)
    def rand_1m(ml=5):
        v = v0
        for _ in range(rng.randint(0, ml)):
            v = apply_op(rng.choice([MP, ML, MR]), v)
        return v
    def rand_2m(mw=5):
        u = compose_1mark_to_sp(rand_1m(4), rand_1m(4), rng.choice(["P", "S"]))
        for _ in range(rng.randint(0, mw)):
            u = apply_op(rng.choice([TP, TL]), u)
        return u

    for _ in range(50):
        u, w = rand_2m(4), rand_2m(4)
        lhs = glue_sp_bilinear(u, w)
        x, y, z, t, d = xyzt(u)
        xp, yp, zp, tp, dp = xyzt(w)
        # z = z0 + t; actual term is q*(z0*tp + t*z0p + t*tp) = q*(z*tp + t*zp - t*tp)
        qterm = p_add(p_add(p_mul(x, xp), p_mul(x, zp)),
                      p_add(p_mul(z, xp), p_add(p_mul(z, tp), p_add(p_mul(t, zp), p_mul(t, tp), -1))))
        rhs = p_mul_q(p_add(p_mul_q(qterm, 1), p_mul(d, p_add(yp, xp, -1))), 2)
        assert lhs == rhs, f"Identity fail!\n{p_str(lhs)}\nvs\n{p_str(rhs)}"
    print("[PASS] Exact closed form verified on 50 random pairs:")
    print("  D_H / q^2 = q(xx' + xz' + zx' + zt' + tz') - d*d'  where d = x - y!")

    # NOW CHECK: is d = x - y ALWAYS >= 0? Is x >= 0? Is d <= q*z or d <= z + q*x or ...?!
    # Print (x, y, z, t, d) on small examples!
    print("\n=== Sample (x, y, z, t, d) ===")
    for name, u in [
        ("P(v0,v0)", compose_1mark_to_sp(v0, v0, "P")),
        ("TP(P(v0,v0))", apply_op(TP, compose_1mark_to_sp(v0, v0, "P"))),
        ("TL(P(v0,v0))", apply_op(TL, compose_1mark_to_sp(v0, v0, "P"))),
        ("S(v0,v0)", compose_1mark_to_sp(v0, v0, "S")),
        ("TP(S(v0,v0))", apply_op(TP, compose_1mark_to_sp(v0, v0, "S"))),
        ("TL(S(v0,v0))", apply_op(TL, compose_1mark_to_sp(v0, v0, "S"))),
        ("P(Pv0,v0)", compose_1mark_to_sp(apply_op(MP, v0), v0, "P")),
        ("P(Lv0,v0)", compose_1mark_to_sp(apply_op(ML, v0), v0, "P")),
        ("P(PLv0,v0)", compose_1mark_to_sp(apply_op(ML, apply_op(MP, v0)), v0, "P")),
        ("P(Pv0,Pv0)", compose_1mark_to_sp(apply_op(MP, v0), apply_op(MP, v0), "P")),
        ("S(Pv0,v0)", compose_1mark_to_sp(apply_op(MP, v0), v0, "S")),
        ("S(Pv0,Pv0)", compose_1mark_to_sp(apply_op(MP, v0), apply_op(MP, v0), "S")),
    ]:
        x, y, z, t, d = xyzt(u)
        print(f"  {name:14s}: x={p_str(x):10s} | y={p_str(y):10s} | d={p_str(d):10s} | z={p_str(z):12s} | t={p_str(t)}")

    # Check inequalities over 1000 random 2-mark blocks!
    neg_x = neg_d = neg_qx_d = neg_y_qx_d = neg_qz_d = neg_qxz_d = neg_z_d = 0
    neg_dd = 0
    bad_examples = {}
    for idx in range(1000):
        u = rand_2m(5)
        x, y, z, t, d = xyzt(u)
        if not p_is_nonneg(x):
            neg_x += 1
            bad_examples.setdefault("x", (idx, x, y, z, t, d))
        if not p_is_nonneg(d):
            neg_d += 1
            bad_examples.setdefault("d", (idx, x, y, z, t, d))
        # Check d <= q*(x + z)!! Because if d <= q*(x+z), then:
        #   q(x*x' + x*z' + z*x') - d*d' = q*(y+d)*x' + q*z*x' + q*x*z' - d*d'
        #   Even simpler: test q*x - d, q*z - d, q*(x+z) - d, q*(x+z) - (d - y)!
        if not p_is_nonneg(p_add(p_mul_q(x, 1), d, -1)):
            neg_qx_d += 1
        if not p_is_nonneg(p_add(p_mul_q(z, 1), d, -1)):
            neg_qz_d += 1
        if not p_is_nonneg(p_add(p_mul_q(p_add(x, z), 1), d, -1)):
            neg_qxz_d += 1
            bad_examples.setdefault("qxz-d", (idx, x, y, z, t, d))
        if not p_is_nonneg(p_add(z, d, -1)):
            neg_z_d += 1
            bad_examples.setdefault("z-d", (idx, x, y, z, t, d))
        if not p_is_nonneg(p_add(p_add(y, p_mul_q(x, 1)), d, -1)):
            neg_y_qx_d += 1
        # Check q*y + q*z - d? No, check the EXACT single-side dominance:
        #   We want q(x*x' + x*z' + z*x' + z*t' + t*z') - d*d' >= 0!
        #   Note: if d <= z AND d <= q*x? No, check if d <= q*z + q*x + y -> no, in d*d',
        #   q*x*x' - d*d' = (q - 1)d*d' + q(y*x' + d*y')!
        #   So (q*x + q*z) - d >= 0 gives d'*(q(x+z) - d) >= 0 (if d' >= 0)!
    print(f"\n=== 1000 random 2m stats ===")
    print(f"  neg_x={neg_x}, neg_d={neg_d}, neg_z-d={neg_z_d}, neg_qx-d={neg_qx_d}, neg_qz-d={neg_qz_d}, neg_q(x+z)-d={neg_qxz_d}, neg_y+qx-d={neg_y_qx_d}")
    for k, ex in bad_examples.items():
        print(f"  bad {k}: x={p_str(ex[1])}, y={p_str(ex[2])}, z={p_str(ex[3])}, t={p_str(ex[4])}, d={p_str(ex[5])}")

    # Check action of TP, TL on (x, y, z, t, d) AND full 15-dim vector!
    print("\n=== Action of T_P and T_L on x, y, z, t, d! ===")
    from sp_lib import apply_transpose
    def make_s(d):
        L = [()] * 15
        for k, v in d.items(): L[PAIR_IDX[k]] = v
        return L
    for name, L in [
        ("x = u04 - u13", make_s({(0,4):(1,), (1,3):(-1,)})),
        ("y = u12", make_s({(1,2):(1,)})),
        ("d = u04 - u13 - u12", make_s({(0,4):(1,), (1,3):(-1,), (1,2):(-1,)})),
        ("z = u02+u22+u23+u24", make_s({(0,2):(1,), (2,2):(1,), (2,3):(1,), (2,4):(1,)})),
        ("t = u24", make_s({(2,4):(1,)})),
    ]:
        for oname, op in [("TP^T", TP), ("TL^T", TL)]:
            res = apply_transpose(op, L)
            parts = [f"({p_str(res[i])})*{PAIRS[i]}" for i in range(15) if res[i]]
            print(f"  {oname}({name}) = " + " + ".join(parts))

    # WAIT! Check if q*x - d >= 0 fails only on S(v0, v0) or also P(v0, v0)!
    # Recall on P(v0, v0): x=2, y=0, d=2, z=4, t=2!!
    # So d = 2, z = 4, q*x = 2q < 2 = d!
    # Wait: how does P(v0, v0) U P(v0, v0) = K_{2,4} stay nonnegative?!
    #   q*(x*x' + x*z' + z*x' + z*t' + t*z') - d*d'
    #   = q*(4 + 8 + 8 + 8 + 8) - 4 = 36q - 4!!
    # Wait: IT HAS -4 AT q^0!! Because on P(v0,v0), d = 2, and q^2 * (-4) = -4q^2 — WAIT!
    # Why did K_{2,4} have +4q^3 + 0*q^4 + 12q^5 + 7q^6 + q^7?!
    # Let's check P(v0, v0): u_{04}, u_{13}, u_{12}, u_{02}, u_{22}, u_{23}, u_{24}!!
    u_p = compose_1mark_to_sp(v0, v0, "P")
    print("\n=== Full 15-dim vector of P(v0, v0) ===")
    for i, p in enumerate(u_p):
        if p:
            print(f"  {PAIRS[i]} ({SP_NAMES[PAIRS[i][0]]},{SP_NAMES[PAIRS[i][1]]}): {p_str(p)}")
    print("  CHECK glue(P(v0,v0), P(v0,v0)):", p_str(glue_sp_bilinear(u_p, u_p)))
    # Check P(v0,v0): x = 2q, y = 0, d = 2q, z = 2 + 2q, t = 2! So d = 2q, q*x = 2q^2, q*(x+z) = 2q + 4q^2!
    # Compare d = 2q against q*z = 2q + 2q^2:  d <= q*z (!!) — WAIT! Check why neg_qz-d happened!
    u_s = compose_1mark_to_sp(v0, v0, "S")
    print("\n=== Full 15-dim vector of S(v0, v0) ===")
    for i, p in enumerate(u_s):
        if p:
            print(f"  {PAIRS[i]} ({SP_NAMES[PAIRS[i][0]]},{SP_NAMES[PAIRS[i][1]]}): {p_str(p)}")


if __name__ == "__main__":
    main()