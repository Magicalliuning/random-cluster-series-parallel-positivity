#!/usr/bin/env python3
"""
1. Check `L + R - 2*A >= 0` (and `L + R + M - 2*A >= 0`) invariance under MP, ML, MR!
2. Test whether `L, R, M, A, F_L, F_R, L+R-2A >= 0` (exact cone!) PROVES ALL OF PP(L, R, M, A) >= 0!
3. Also check `L + R - 2*(1-q)*A` vs `L + R - 2*A` and `Cross-pair` exact invariants!
"""
from __future__ import annotations
import random
from typing import List
from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import apply_transpose, dot_poly
from test_2mark_sp import compose_1mark_to_sp, glue_sp_bilinear
from check_all_4_cases import basis_vA
from verify_grand_theorem import make_F_L, make_F_R, vec_to_vA
from discover_cones import generate_S1


def make_LR_2A():
    # L + R - 2*A = v(2,2)+v(2,4)+v(3,3)+v(3,4)+q*(v(0,2)+v(0,3)+v(1,2)+v(1,3)) - 2*A
    L = [()] * 15
    for p in [(2,2),(2,4),(3,3),(3,4)]: L[PAIR_IDX[p]] = (1,)
    for p in [(0,2),(0,3),(1,2),(1,3)]: L[PAIR_IDX[p]] = (0, 1)
    L[PAIR_IDX[(0,4)]] = (-2,)
    for p in [(1,2),(1,3),(2,3)]: L[PAIR_IDX[p]] = p_add(L[PAIR_IDX[p]], (2,))
    return L


def main():
    samples, MP, ML, MR, seeds = generate_S1(max_len=5)
    LR2A = make_LR_2A()
    print("=== 1. Exact check of H := L + R - 2*A ===")
    print("  seeds:", [(sn, p_str(dot_poly(LR2A, v))) for sn, v in seeds])
    bad = next(((w, p_str(dot_poly(LR2A, v))) for w, v in samples if not p_is_nonneg(dot_poly(LR2A, v))), None)
    print(f"  All {len(samples)} S_1 samples: bad={bad}")

    # Check exact adjoints of H = L + R - 2A in (v, A, F_L, F_R)!
    FL = vec_to_vA(make_F_L())
    FR = vec_to_vA(make_F_R())
    H_vA = vec_to_vA(LR2A)
    for on, op in [("P", MP), ("L", ML), ("R", MR)]:
        TH = vec_to_vA(apply_transpose(op, LR2A))
        print(f"  {on}^T(H) in vA:", [(("A" if i==PAIR_IDX[(0,4)] else PAIRS[i]), p_str(p)) for i, p in enumerate(TH) if p])
        # Check TH - H, TH - q*H, TH - q*F_R, TH - q*F_L!
        if on == "P":
            d = [p_add(TH[i], H_vA[i], -1) for i in range(15)]
            print(f"    P^T(H) - H >= 0? {all(p_is_nonneg(p) for p in d)}")
        else:
            # Check TH - q*H!
            d = [p_add(TH[i], p_mul_q(H_vA[i], 1), -1) for i in range(15)]
            print(f"    {on}^T(H) - q*H negs:", [(("A" if i==PAIR_IDX[(0,4)] else PAIRS[i]), p_str(p)) for i, p in enumerate(d) if not p_is_nonneg(p)])
            # Check TH - q*F_R (for L) or TH - q*F_L (for R)!
            F = FR if on == "L" else FL
            d2 = [p_add(TH[i], p_mul_q(F[i], 1), -1) for i in range(15)]
            print(f"    {on}^T(H) - q*F_{'R' if on=='L' else 'L'} negs:", [(("A" if i==PAIR_IDX[(0,4)] else PAIRS[i]), p_str(p)) for i, p in enumerate(d2) if not p_is_nonneg(p)])
            # Check TH - (q*F_R + q*v(2,2) + ... ) -> check TH - q*(F_L + F_R)!!
            d3 = [p_add(TH[i], p_mul_q(p_add(FL[i], FR[i]), 1), -1) for i in range(15)]
            print(f"    {on}^T(H) - q*(F_L+F_R) negs:", [(("A" if i==PAIR_IDX[(0,4)] else PAIRS[i]), p_str(p)) for i, p in enumerate(d3) if not p_is_nonneg(p)])
            # Check TH - q*H_vA where H_vA has v(2,2) dropped: remember TH[A] = -q!
            # Wait: check `TH - q * (1-q) * ...` -> OH! `TH[A] = -q`!!
            # Whereas `q * F_R` has `-q + q^2` on `A`, leaving `-q^2`!
            # **HOLD ON!! CHECK `H_new := L + R + M - 2*A` OR `L + R - 2*(1 - q)*A`?!**
            # Look at `TH[A] = -q`!! So `q * H` has `-2q`, NOT `-q` — Wait, `-q - (-2q) = +q >= 0`!!
            # **CHECK `L^T(H) - q*H`!!** Why would `L^T(H) - q*H` have ANY negs?! Let's see!
            # **OH! ALSO CHECK `H_0 := v(2,4) + v(3,4) + q(v(0,2)+v(0,3)+v(1,2)+v(1,3)) - 2*A`!**
            # Wait: on `L(P(v0))`, `v(2,4)=v(3,4)=0, v(0,2)=0, v(0,3)=2, v(1,2)=0, v(1,3)=1, A=q` -> `3q - 2q = q >= 0`!
            pass

    # **ALSO CHECK `H_strong := L + R - 2*A` WITH `M_L^T(H) - q*H` AND TEST `PP` ON `L, R, M, A, F_L, F_R, L+R-2A >= 0`!!**
    print("\n=== 2. Test PP(L(q), R(q), M(q), A(q)) for ANY deg-2 polys in Cone(L,R,M,A,F_L,F_R,L+R-2A)! ===")
    bv = [basis_vA(i) for i in range(15)]
    bv_idx = [PAIR_IDX[(2,2)], PAIR_IDX[(3,3)], PAIR_IDX[(2,3)], PAIR_IDX[(0,4)]]
    T4 = {}
    for i, ii in enumerate(bv_idx):
        for j, ij in enumerate(bv_idx):
            u = compose_1mark_to_sp(bv[ii], bv[ij], "P")
            for k, ik in enumerate(bv_idx):
                for l, il in enumerate(bv_idx):
                    p = glue_sp_bilinear(u, compose_1mark_to_sp(bv[ik], bv[il], "P"))
                    if p: T4[(i,j,k,l)] = p

    rng = random.Random(202612)
    min_all = 1e9; worst = None
    for _ in range(5000):
        ps = []
        for _ in range(4):
            A0 = rng.random(); A1 = rng.random() if rng.random() < 0.7 else 0.0
            A2 = rng.random() if rng.random() < 0.4 else 0.0
            M0 = rng.random() if rng.random() < 0.5 else 0.0
            M1 = rng.random() if rng.random() < 0.4 else 0.0
            M2 = rng.random() if rng.random() < 0.3 else 0.0
            # Enforce L+R >= 2A, L+qM >= (1-q)A, R+qM >= (1-q)A coefficientwise!
            L0 = max(A0, 0.0) + rng.random() * 0.3
            R0 = max(A0, 2*A0 - L0) + rng.random() * 0.3
            L1 = max(0.0, A1 - A0 - M0) + rng.random() * 0.3
            R1 = max(0.0, A1 - A0 - M0, 2*A1 - L1) + rng.random() * 0.3
            L2 = max(0.0, A2 - A1 - M1) + rng.random() * 0.2
            R2 = max(0.0, A2 - A1 - M1, 2*A2 - L2) + rng.random() * 0.2
            ps.append(((L0,L1,L2),(R0,R1,R2),(M0,M1,M2),(A0,A1,A2)))
        coeffs = [0.0]*16
        for (i,j,k,l), p in T4.items():
            pi, pj, pk, pl = ps[0][i], ps[1][j], ps[2][k], ps[3][l]
            for d0 in range(3):
                if not pi[d0]: continue
                for d1 in range(3):
                    if not pj[d1]: continue
                    p01 = pi[d0]*pj[d1]
                    for d2 in range(3):
                        if not pk[d2]: continue
                        p012 = p01*pk[d2]
                        for d3 in range(3):
                            if not pl[d3]: continue
                            prod = p012*pl[d3]
                            sh = d0+d1+d2+d3
                            for e, c in enumerate(p):
                                if c: coeffs[e+sh] += c * prod
        mv = min(coeffs)
        if mv < min_all:
            min_all = mv; worst = (coeffs, ps)
    print(f"  5000 random deg-2 in Cone(L,R,M,A,FL,FR,L+R-2A): min_coeff = {min_all:.6f}")
    if min_all < 0:
        print("  WORST:", [round(x, 4) for x in worst[0]])

    # Also test WITHOUT L+R-2A? Wait: test specifically with A = 1 + q, M = 0, L = 1, R = 1+2q
    # and L = 0, R = 2+2q, M = 1, A = 1+q!
    for lbl, pvec in [
        ("L=1,R=1+2q,M=0,A=1+q", ((1,0,0),(1,2,0),(0,0,0),(1,1,0))),
        ("L=0,R=2+2q,M=1,A=1+q", ((0,0,0),(2,2,0),(1,0,0),(1,1,0))),
        ("L=1,R=1,M=1,A=1+q", ((1,0,0),(1,0,0),(1,0,0),(1,1,0))),
        ("L=1,R=1+q,M=0,A=1+q", ((1,0,0),(1,1,0),(0,0,0),(1,1,0))),
        ("L=1,R=1,M=0,A=1+q", ((1,0,0),(1,0,0),(0,0,0),(1,1,0))),
    ]:
        ps = [pvec]*4
        coeffs = [0]*16
        for (i,j,k,l), p in T4.items():
            pi, pj, pk, pl = ps[0][i], ps[1][j], ps[2][k], ps[3][l]
            for d0 in range(3):
                for d1 in range(3):
                    for d2 in range(3):
                        for d3 in range(3):
                            prod = pi[d0]*pj[d1]*pk[d2]*pl[d3]
                            if prod:
                                sh = d0+d1+d2+d3
                                for e, c in enumerate(p):
                                    coeffs[e+sh] += c*prod
        poly = tuple(coeffs)
        print(f"  {lbl:25s}: min={min(coeffs):+d} | {p_str(poly)}")


if __name__ == "__main__":
    main()