#!/usr/bin/env python3
"""
Systematically discover ALL tight <M_P, M_L, M_R>-invariant inequalities in Z[q]^{15}
on 1-mark SP blocks S_1 = <M_P, M_L, M_R>^* {v0, ps, pt, is, it}!
Specifically:
  1. Look for ALL inequalities of the form:
       c_0 * v^{(k)} + c_1 * v^{(k+1)} >= 0   (and up to degree 2: k, k+1, k+2)
     especially upper bounds on A = v(0,4) - v(1,2) - v(1,3) - v(2,3) and on (1-q)*A!
  2. Test a rich library of exact candidate functionals H for invariance under {MP^T, ML^T, MR^T}!
  3. Find the exact minimal cone closing PP = P(K_a, K_b, K_c, K_d)!
"""
from __future__ import annotations
from collections import deque
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import apply_transpose, dot_poly
from test_2mark_sp import compose_1mark_to_sp, glue_sp_bilinear
from verify_grand_theorem import make_F_L, make_F_R, vec_to_vA
from check_all_4_cases import basis_vA


def generate_S1(max_len: int = 6):
    MP = build_op_P(); ML = build_op_extend("s"); MR = build_op_extend("t")
    v0 = base_v0()
    v_ps = [(1,) if i==PAIR_IDX[(2,4)] else () for i in range(15)]
    v_pt = [(1,) if i==PAIR_IDX[(3,4)] else () for i in range(15)]
    v_is = [(1,) if i==PAIR_IDX[(2,2)] else () for i in range(15)]
    v_it = [(1,) if i==PAIR_IDX[(3,3)] else () for i in range(15)]
    seeds = [("v0", v0), ("ps", v_ps), ("pt", v_pt), ("is", v_is), ("it", v_it)]
    seen = {}
    q = deque()
    for name, v in seeds:
        tv = tuple(v)
        if tv not in seen:
            seen[tv] = name
            q.append((v, name, 0))
    out = []
    while q:
        v, w, d = q.popleft()
        out.append((w, v))
        if d < max_len:
            for ch, op in [("P", MP), ("L", ML), ("R", MR)]:
                nv = apply_op(op, v)
                tnv = tuple(nv)
                if tnv not in seen:
                    seen[tnv] = ch + "(" + w + ")"
                    q.append((nv, ch + "(" + w + ")", d + 1))
    return out, MP, ML, MR, seeds


def find_minimal_cover_for_A(samples, MP, ML, MR, seeds):
    """
    Search ALL simple functionals of the form:
      (1 - q)*A <= sum_{i} c_i(q) * v_i   with c_i in {0, 1, q, 2, 2q}
    or
      A <= sum_{i} c_i(q) * v_i
    Notice we ONLY care about the 10 indices involved in PP:
      (0,2), (0,3), (1,2), (1,3), (2,2), (2,3), (2,4), (3,3), (3,4), (1,4), (4,4)!
    """
    # Check single-term / small-subset upper bounds on A and (1-q)*A!
    def A_of(v):
        return p_add(p_add(p_add(v[PAIR_IDX[(0,4)]], v[PAIR_IDX[(1,2)]], -1), v[PAIR_IDX[(1,3)]], -1), v[PAIR_IDX[(2,3)]], -1)

    # First check: which coordinates can cancel A = v04 - v12 - v13 - v23?
    # Build matrix of (v_0, v_1, ..., v_14) at (k=0, k=1, k=2) for samples!
    # Wait: even smarter! Recall for F_R:
    #   F_R = v(3,3) + v(3,4) + q*(v(0,3)+v(1,3)+v(2,3)) - (1-q)*A
    # Notice F_R uses (3,3), (3,4), q*(0,3), q*(1,3), q*(2,3)!
    # What about `F_sym`: (1 - q)*A <= v(2,4) + v(3,4) + ...?
    # Check ALL subsets of size <= 5 of { (2,2), (3,3), (2,4), (3,4), (1,4), (4,4), (1,1), (0,1), q*(0,2), q*(0,3), q*(1,2), q*(1,3), q*(2,3) }!
    atoms = [
        ("(2,2)", PAIR_IDX[(2,2)], 0),
        ("(3,3)", PAIR_IDX[(3,3)], 0),
        ("(2,4)", PAIR_IDX[(2,4)], 0),
        ("(3,4)", PAIR_IDX[(3,4)], 0),
        ("(1,4)", PAIR_IDX[(1,4)], 0),
        ("(4,4)", PAIR_IDX[(4,4)], 0),
        ("q(0,2)", PAIR_IDX[(0,2)], 1),
        ("q(0,3)", PAIR_IDX[(0,3)], 1),
        ("q(1,2)", PAIR_IDX[(1,2)], 1),
        ("q(1,3)", PAIR_IDX[(1,3)], 1),
        ("q(2,3)", PAIR_IDX[(2,3)], 1),
        ("q(0,1)", PAIR_IDX[(0,1)], 1),
        ("q(2,2)", PAIR_IDX[(2,2)], 1),
        ("q(3,3)", PAIR_IDX[(3,3)], 1),
        ("q(2,4)", PAIR_IDX[(2,4)], 1),
        ("q(3,4)", PAIR_IDX[(3,4)], 1),
        ("q(1,4)", PAIR_IDX[(1,4)], 1),
        ("q(1,1)", PAIR_IDX[(1,1)], 1),
    ]
    # Precompute for each sample: target = (1-q)*A(v), and each atom's poly
    # Filter to samples with A(v) != 0 and degree <= 5!
    nz_samps = [(w, v, A_of(v)) for w, v in samples if A_of(v)]
    print(f"Total samples={len(samples)}, with A!=0: {len(nz_samps)}")

    # Check exact symmetric bounds on (1-q)*A:
    def check_L(name, L_vec):
        # Check on all samples
        for w, v in samples:
            if not p_is_nonneg(dot_poly(L_vec, v)):
                return False, f"FAIL @{w}: {p_str(dot_poly(L_vec, v))}"
        # Check invariance vs {0, 1, q} in (v, A)
        invs = []
        for oname, op in [("P", MP), ("L", ML), ("R", MR)]:
            TL = apply_transpose(op, L_vec)
            hit = None
            for mult_n, mult in [("0", ()), ("1", (1,)), ("q", (0,1))]:
                diff = vec_to_vA([p_add(TL[i], p_mul(mult, L_vec[i]), -1) for i in range(15)])
                if all(p_is_nonneg(p) for p in diff):
                    hit = mult_n
                    break
            invs.append(f"{oname}:{hit}")
        return True, " ".join(invs)

    def make_bound(rhs_terms: List[Tuple[int, int, int]], lhs_mode: str = "(1-q)A") -> List[Poly]:
        L = [()] * 15
        for idx, qsh, c in rhs_terms:
            L[idx] = p_add(L[idx], p_mul_q((c,), qsh))
        if lhs_mode == "(1-q)A":
            lhs = (-1, 1)
        elif lhs_mode == "A":
            lhs = (-1,)
        elif lhs_mode == "(1-q)v04":
            L[PAIR_IDX[(0,4)]] = p_add(L[PAIR_IDX[(0,4)]], (-1, 1))
            return L
        elif lhs_mode == "(2-q)(1-q)A":
            lhs = (-2, 3, -1)
        L[PAIR_IDX[(0,4)]] = p_add(L[PAIR_IDX[(0,4)]], lhs)
        for p in [(1,2),(1,3),(2,3)]:
            L[PAIR_IDX[p]] = p_add(L[PAIR_IDX[p]], lhs, -1)
        return L

    # Test symmetric candidates for (1-q)A and 2(1-q)A!
    cands = [
        ("F_L", make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        ("F_sym1: (2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)+2(2,3)) >= 2(1-q)A",
         [p_add(x, y) for x, y in zip(make_F_L(), make_F_R())]),
        ("F_sym2: (2,4)+(3,4)+q((0,2)+(0,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1)])),
        ("F_sym3: (2,4)+(3,4)+(1,4)+q((0,2)+(0,3)+(1,2)+(1,3)) >= 2(1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(1,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1)])),
        ("F_sym4: (2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)+(2,3)) >= 2(1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        ("F_sym5: (2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1)])),
        ("F_sym6: (2,4)+(3,4)+q((0,2)+(0,3)+(2,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        ("F_sym7: (2,4)+(3,4)+(1,4)+q((0,2)+(0,3)+(2,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(1,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        ("F_sym8: (2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)+(2,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        ("F_sym9: (2,2)+(3,3)+(2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)+2(2,3)) >= 2(1-q)A",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1),(PAIR_IDX[(2,3)],1,2)])),
        ("F_2x: (2,4)+(3,4)+2(1,4)+q((0,2)+(0,3)) >= 2(1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(1,4)],0,2),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1)])),
        # Test exact (1-q)A <= (2,2)+(3,3)+(2,4)+(3,4)+q((0,2)+(0,3)+...) with NO (2,2)+(3,3):
        ("F_no22: (2,4)+(3,4)+q((0,2)+(0,3)+(1,2)+(1,3)) - (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(1,3)],1,1)])),
        # Test F_L with (2,2) dropped:
        ("F_L_no22: (2,4)+q((0,2)+(1,2)+(2,3)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(2,3)],1,1)])),
        # Test F_L with (2,3) dropped:
        ("F_L_no23: (2,2)+(2,4)+q((0,2)+(1,2)) >= (1-q)A",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(1,2)],1,1)])),
        # Test F_L for A (not (1-q)A)!:
        ("F_L_strong: (2,2)+(2,4)+q((0,2)+(1,2)+(2,3)) >= A",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(1,2)],1,1),(PAIR_IDX[(2,3)],1,1)], "A")),
        # Test Q_R = v(3,3)+v(3,4)+q*(v(0,3)+v(1,3)+v(2,3)+v(0,4)-v(1,2)) - A (recall this IS F_R!)
        # Test **(2-q) * (1-q) * A** or **A <= (1,2)+(1,3)+2(2,3)+(2,4)+(3,4)**!
        ("B_1: (1,2)+(1,3)+2(2,3)+(2,4)+(3,4) >= A",
         make_bound([(PAIR_IDX[(1,2)],0,1),(PAIR_IDX[(1,3)],0,1),(PAIR_IDX[(2,3)],0,2),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1)], "A")),
        # **WHOA!! CHECK `B_2`: `v(0,4) - v(1,2) - v(1,3) - v(2,3) <= v(1,2) + v(1,3) + v(2,3) + v(2,4) + v(3,4) + q*(v(0,2)+v(0,3))`?!**
        ("B_2: (1,2)+(1,3)+(2,3)+(2,4)+(3,4) >= A",
         make_bound([(PAIR_IDX[(1,2)],0,1),(PAIR_IDX[(1,3)],0,1),(PAIR_IDX[(2,3)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1)], "A")),
        # **CHECK `v(0,4) <= q*(v(0,2)+v(0,3)) + v(1,2) + v(1,3) + v(2,3) + v(2,4) + v(3,4)`?!**
        ("B_3: q((0,2)+(0,3)) + (1,2)+(1,3)+(2,3)+(2,4)+(3,4) >= v(0,4)",
         make_bound([(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,2)],0,1),(PAIR_IDX[(1,3)],0,1),(PAIR_IDX[(2,3)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1)], "A")),
        # **CHECK `B_4`: `q*((0,2)+(0,3)+(1,2)+(1,3)) + (2,4)+(3,4) + (2,2)+(3,3) + 2*(2,3) >= (1-q)*v(0,4)`!!**
        ("B_4: q((0,2)+(0,3)) + (2,4)+(3,4) + (2,2)+(3,3) + 2*(2,3) >= (1-q)*v(0,4)",
         make_bound([(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(2,3)],0,2)], "(1-q)v04")),
        # **CHECK `B_5`: `q*((0,2)+(0,3)) + (2,4)+(3,4) + (2,3) >= (1-q)*v(0,4)`**
        ("B_5: q((0,2)+(0,3)) + (2,4)+(3,4) + (2,3) >= (1-q)*v(0,4)",
         make_bound([(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(2,3)],0,1)], "(1-q)v04")),
        # **CHECK `B_6`: `(1-q)*v(0,4) <= v(2,4)+(3,4)+(2,2)+(3,3)+2(2,3)+q((0,2)+(0,3)+(1,2)+(1,3))` (that's F_L+F_R + ...)**
        # **CHECK `F_R` WITH `v(1,2)` ON LHS: `v(3,3)+v(3,4)+q((0,3)+(1,3)+(2,3)) >= (1-q)*(v(0,4) - v(1,2) - v(1,3) - v(2,3))`**
        # **WAIT: TEST `G_2 := (2,2)+(2,4)+(3,3)+(3,4) + q((0,2)+(0,3)) - (1-q)*v(0,4)`!!**
        ("G_2: (2,2)+(2,4)+(3,3)+(3,4)+q((0,2)+(0,3)) >= (1-q)*v(0,4)",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1)], "(1-q)v04")),
        ("G_3: (2,2)+(2,4)+(3,3)+(3,4)+(2,3)+q((0,2)+(0,3)) >= (1-q)*v(0,4)",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(2,3)],0,1),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1)], "(1-q)v04")),
        ("G_4: (2,2)+(2,4)+(3,3)+(3,4)+2(2,3)+q((0,2)+(0,3)+(0,4)) >= (1-q)*v(0,4) -> (1-2q)v04",
         make_bound([(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(2,3)],0,2),(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1)], "(1-q)v04")),
        # **WAIT!! `F_L + F_R` ALREADY HAS `2*(1-q)*A`!! TEST `F_L_plus_1`: `v(2,2)+v(2,4)+q(v(0,2)+v(1,2)+v(2,3)) >= (1-q)*v(0,4)`!!**
        # **NO!! CHECK `F_1m_v04`: `q*((0,2)+(0,3)+(0,4)) + (2,2)+2(2,3)+(2,4)+(3,3)+(3,4)` = `phi(v)`!**
        # **CHECK `(1,2)+(1,3)` vs `(0,4)` WITH `v(1,4)`!!**
        ("H_1: (1,4)+(2,4)+(3,4) >= v(0,4) - (1,2) - (1,3) - (2,3)",
         make_bound([(PAIR_IDX[(1,4)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1)], "A")),
        # **CHECK `v(0,4) <= q*(v(0,2)+v(0,3)) + v(1,2)+v(1,3)+v(2,3) + v(2,4)+v(3,4) + v(2,2)+v(3,3)`?!**
        ("H_2: q((0,2)+(0,3)) + (2,2)+(3,3)+(2,4)+(3,4) >= A",
         make_bound([(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1)], "A")),
        # **CHECK `H_3`: `q*((0,2)+(0,3)) + (2,4)+(3,4) + (2,2)+(3,3) + 2(2,3) >= A`!!**
        ("H_3: q((0,2)+(0,3)) + (2,2)+(3,3)+(2,4)+(3,4)+2(2,3) >= A",
         make_bound([(PAIR_IDX[(0,2)],1,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(2,2)],0,1),(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(2,4)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(2,3)],0,2)], "A")),
        # **WHOA!! CHECK `F_04_vs_12`: `v(2,2)+(2,4)+q((0,2)+(1,2)+(2,3)) >= (1-q)*(v(0,4)-v(1,2)-v(1,3)-v(2,3))`**
        # **CHECK `F_R` WITH `v(1,2)` INCLUDED: `q*v(0,4) + v(3,3)+v(3,4)+q(v(0,3)+v(1,3)+v(2,3)) >= A`!!**
        ("F_R_plus_12: F_R + q*(1,2) >= 0",
         make_bound([(PAIR_IDX[(3,3)],0,1),(PAIR_IDX[(3,4)],0,1),(PAIR_IDX[(0,3)],1,1),(PAIR_IDX[(1,3)],1,1),(PAIR_IDX[(2,3)],1,1),(PAIR_IDX[(1,2)],1,1)])),
    ]
    print("\n=== Testing candidate 1-mark inequalities ===")
    for name, L in cands:
        ok, info = check_L(name, L)
        print(f"  {'[OK]' if ok else '[NO]'} {name:65s} | {info}")

    # **NOW CHECK `v(0,4) <= q*(v(0,2)+v(0,3)+v(0,4)) + ...` — SPECIFICALLY, CHECK `PP(a, b, c, d)`**
    # **WITH `F_L`, `F_R`, AND `A`, AND `H_2` (WAIT: CHECK `H_2` AND `F_R` WITH `2`?)**
    # Let's check exact **K_a** `PP(a, b, c, d)` with **A, F_L, F_R** on `a, b, c, d`!
    # Also check **EXACT** `15`-dim inequalities satisfied by `samples` involving `v(0,2), v(0,3), v(1,2), v(1,3), v(2,2), v(2,3), v(2,4), v(3,3), v(3,4), v(0,4)` of the form:
    #   `sum c_i v_i >= 0` with `c_i in {-1, 0, 1}`! (Quick check of ALL `v(0,4)` upper bounds of size <= 4!)
    print("\n=== Searching ALL exact q-linear inequalities of form (1-q)A <= a1 + a2 + a3 (all coeffs 1!) ===")
    # Precompute integer bit-safe checks on first 300 samples with A!=0
    short = nz_samps[:300]
    def atom_poly(at):
        _, idx, qsh = at
        return lambda v: p_mul_q(v[idx], qsh)
    # Single atom >= (1-q)A:
    for nm, idx, qsh in atoms:
        if all(p_is_nonneg(p_add(p_mul_q(v[idx], qsh), p_mul((-1, 1), a), 1)) for _, v, a in short):
            print(f"  SINGLE: (1-q)A <= {nm}")
    # Pairs of atoms:
    found_pairs = []
    for i in range(len(atoms)):
        for j in range(i, len(atoms)):
            _, i1, q1 = atoms[i]; _, i2, q2 = atoms[j]
            if all(p_is_nonneg(p_add(p_add(p_mul_q(v[i1], q1), p_mul_q(v[i2], q2)), p_mul((-1, 1), a), 1)) for _, v, a in short):
                found_pairs.append((atoms[i][0], atoms[j][0]))
    print(f"  PAIRS (len={len(found_pairs)}): {found_pairs[:15]}")


if __name__ == "__main__":
    samples, MP, ML, MR, seeds = generate_S1(max_len=5)
    find_minimal_cover_for_A(samples, MP, ML, MR, seeds)