#!/usr/bin/env python3
"""Find exact Q>=0[q] sum-of-products certificates in {L, R, FL, FR, B, M, l, r}
for the remaining reduced Cross-pair base cases (SPS, PS, PLPS, PLP, PLPL, etc.).
Uses pure-Python exact Fraction simplex/peeling (zero floats!)."""
from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Tuple
from explore_sp import p_add, p_mul_q, p_mul, p_is_nonneg, p_str
from check_tubes_and_xc import xc_compose_1m, xc_apply_op
from prove_tubes_and_4block import build_xc_kernel_and_ops
from check_all_4_cases import basis_vA

K_raw, TP, TL, TR = build_xc_kernel_and_ops()
K_xc = [[()]*91 for _ in range(91)]
if isinstance(K_raw, dict):
    for (i, j), v in K_raw.items():
        K_xc[i][j] = v
        K_xc[j][i] = v
else:
    for i in range(91):
        row = K_raw[i]
        for j, v in (row.items() if isinstance(row, dict) else enumerate(row)):
            if v:
                K_xc[i][j] = v


def op_mat(ch: str):
    M = [[()]*91 for _ in range(91)]
    for j in range(91):
        u = [()]*91
        u[j] = (1,)
        v = xc_apply_op(u, ch)
        for i in range(91):
            if v[i]:
                M[i][j] = v[i]
    return M


def mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    C = [[()]*n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if not aik:
                continue
            for j in range(n):
                bkj = B[k][j]
                if bkj:
                    C[i][j] = p_add(C[i][j], p_mul(aik, bkj))
    return C


OPS = {"P": op_mat("P"), "L": op_mat("L"), "R": op_mat("R")}


def K_of_W(W: str):
    M = K_xc
    for ch in reversed(W):
        M = mat_mul(mat_T(OPS[ch]), M)
    return M


BV = [basis_vA(i) for i in range(15)]


def addv(vs):
    out = [()]*15
    for c, v in vs:
        for k in range(15):
            if v[k]:
                out[k] = p_add(out[k], p_mul(v[k], (c,)))
    return out


# 4-block generators in (B=0, d=1):
#   L = B + d, R = B - d, FL = qB + d, FR = qB - d, B = B
GEN1 = {
    "B": {0: (1,)},
    "L": {0: (1,), 1: (1,)},
    "R": {0: (1,), 1: (-1,)},
    "f": {0: (0, 1), 1: (1,)},   # FL
    "g": {0: (0, 1), 1: (-1,)},  # FR
}


def expand_word(word: str) -> Dict[Tuple[int, ...], Tuple[int, ...]]:
    cur: Dict[Tuple[int, ...], Tuple[int, ...]] = {(): (1,)}
    for ch in word:
        g = GEN1[ch]
        nxt: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
        for k, p in cur.items():
            for fk, fp in g.items():
                nxt[k + (fk,)] = p_add(nxt.get(k + (fk,), ()), p_mul(p, fp))
        cur = {k: v for k, v in nxt.items() if v}
    return cur


# Exact 2-factor helpers for (i, j) pair:
#   h+(i,j) = L_i L_j + R_i R_j = 2 B_i B_j + 2 d_i d_j
#   h-(i,j) = L_i R_j + R_i L_j = 2 B_i B_j - 2 d_i d_j
#   f+(i,j) = FL_i L_j + FR_i R_j = 2q B_i B_j + 2 d_i d_j
#   f-(i,j) = FL_i R_j + FR_i L_j = 2q B_i B_j - 2 d_i d_j
#   g+(i,j) = FL_i FL_j + FR_i FR_j = 2q^2 B_i B_j + 2 d_i d_j
#   g-(i,j) = FL_i FR_j + FR_i FL_j = 2q^2 B_i B_j - 2 d_i d_j
def build_slice_dict(k1: str, W: str, k2: str, use_LR=(11, 13)):
    KW = K_of_W(W)
    lb, rb = BV[use_LR[0]], BV[use_LR[1]]
    b2 = [
        addv([(1, BV[4]), (1, lb), (1, rb)]),  # 0: B (A=1, L=1, R=1)
        addv([(1, lb), (-1, rb)]),             # 1: d
    ]
    lefts = [(i, j, xc_compose_1m(b2[i], b2[j], k1)) for i in range(2) for j in range(2)]
    rights = [(i, j, xc_compose_1m(b2[i], b2[j], k2)) for i in range(2) for j in range(2)]
    KWw = []
    for i, j, w in rights:
        v = [()]*91
        for a in range(91):
            s = ()
            row = KW[a]
            for b in range(91):
                if row[b] and w[b]:
                    s = p_add(s, p_mul(row[b], w[b]))
            v[a] = s
        KWw.append((i, j, v))
    T = {}
    for i1, j1, u in lefts:
        for i2, j2, kv in KWw:
            val = ()
            for a in range(91):
                if u[a] and kv[a]:
                    val = p_add(val, p_mul(u[a], kv[a]))
            if val:
                T[(i1, j1, i2, j2)] = val
    return T


def coeff_at(T, k, d):
    p = T.get(k, ())
    return p[d] if d < len(p) else 0


def sub_poly_term(T, poly_d, c: Fraction, sh: int):
    for k, p in poly_d.items():
        if not p:
            continue
        cur = T.get(k, {})
        for e, pc in enumerate(p):
            if pc:
                de = e + sh
                cur[de] = cur.get(de, Fraction(0)) - c * pc
                if cur[de] == 0:
                    del cur[de]
        if cur:
            T[k] = cur
        elif k in T:
            del T[k]


def make_all_atoms(T_int):
    # Target: express T_int as sum_{a, sh} c * q^sh * atom_a with c >= 0,
    # where atom_a is a product of 4 factors from {B, L, R, f, g}!
    # To keep it ultra-fast and human-readable, use:
    #   - degree-0 atoms: all 4-words in {L, R, B} (81) -> actually {L,R,f,g,B} = 625!
    # For a single fixed target `T_int` of deg <= 9:
    # Try simple degree-by-degree exact peeling using:
    #   1. All `4`-words in `{L, R, f, g}` at `q^d`? No, solve each degree `d` from low to high!
    # Actually, let's check a super-clean `multiplicative` / `simplex` FEASIBILITY check on:
    #   target polynomial in (q; B_1..B_4, d_1..d_4) of deg <= max_d!
    # Even simpler: check greedy exact peeling with `f-(i,j), g-(i,j), f+(i,j), g+(i,j), h-(i,j), h+(i,j)` + `{L, R, f, g, B}^4`!
    T = {}
    max_d = 0
    for k, p in T_int.items():
        d = {e: Fraction(c) for e, c in enumerate(p) if c}
        if d:
            T[k] = d
            max_d = max(max_d, max(d))
    return T, max_d


def test_greedy_peel(nm, k1, W, k2):
    T_int = build_slice_dict(k1, W, k2)
    # Build exact atoms:
    #   1. `R1 L2 R3 L4`, `L1 R2 L3 R4`, etc. (all 16 `{L, R}^4` and all 16 `{f, g}^4`!)
    #   2. `h-_{ij} B B`, `f-_{ij} B B`, `g-_{ij} B B`, `h+_{ij} B B`, `f+_{ij} B B`, `g+_{ij} B B` (all 6 pairs!)
    #   3. `h-_{13} h-_{24}` etc. (all 3 pairings!)
    # First check manually tailored clean peels for each of the 5 cases!
    T, max_d = make_all_atoms(T_int)
    print(f"=== {nm} (max_d={max_d}) ===")
    if nm == "P U L U P":
        # Manual 4-line exact proof!
        # q^3: (L1 R3 + R1 L3)(L2 R4 + R2 L4) + 12*(L1 L2 B3 B4 + B1 B2 L3 L4)
        p_h13 = expand_word("LBRB"); p_h13_2 = expand_word("RBLB")
        p_hh = {k: p_add(p_add(expand_word("LRLR").get(k,()), expand_word("LRRL").get(k,())),
                         p_add(expand_word("RLLR").get(k,()), expand_word("RLRL").get(k,())))
                for k in set(expand_word("LRLR"))|set(expand_word("LRRL"))|set(expand_word("RLLR"))|set(expand_word("RLRL"))}
        sub_poly_term(T, p_hh, Fraction(1), 3)
        sub_poly_term(T, expand_word("LLBB"), Fraction(12), 3)
        sub_poly_term(T, expand_word("BBLL"), Fraction(12), 3)
        # q^4: RRRR!
        sub_poly_term(T, expand_word("RRRR"), Fraction(1), 4)
        # Print remainder!
        for d in range(3, max_d + 1):
            row = { "".join("Bd"[x] for x in k): str(v[d]) for k, v in sorted(T.items()) if d in v }
            if row:
                print(f"  q^{d}: {row}")
        # Now cancel ALL remaining `-d_i d_j` with `f-_{ij} = FL_i R_j + FR_i L_j` and `g-_{ij} = FL_i FR_j + FR_i FL_j`!
        # Wait: at q^4, dBdB=-12, dBBd=0, ddBB=+8!
        def fm(i, j):
            w1 = ["B"]*4; w1[i]="f"; w1[j]="R"
            w2 = ["B"]*4; w2[i]="g"; w2[j]="L"
            e1, e2 = expand_word("".join(w1)), expand_word("".join(w2))
            return {k: p_add(e1.get(k,()), e2.get(k,())) for k in set(e1)|set(e2)}
        def gm(i, j):
            w1 = ["B"]*4; w1[i]="f"; w1[j]="g"
            w2 = ["B"]*4; w2[i]="g"; w2[j]="f"
            e1, e2 = expand_word("".join(w1)), expand_word("".join(w2))
            return {k: p_add(e1.get(k,()), e2.get(k,())) for k in set(e1)|set(e2)}
        # q^4: dBdB=-12, BdBd=-12 -> 6*fm(0,2) + 6*fm(1,3)!
        sub_poly_term(T, fm(0, 2), Fraction(6), 4)
        sub_poly_term(T, fm(1, 3), Fraction(6), 4)
        # q^5: dBdB=-6, BdBd=-6 -> 3*fm(0,2) + 3*fm(1,3)!
        sub_poly_term(T, fm(0, 2), Fraction(3), 5)
        sub_poly_term(T, fm(1, 3), Fraction(3), 5)
        # q^6: dBdB=-1, BdBd=-1 -> 1/2*gm(0,2) + 1/2*gm(1,3)!
        sub_poly_term(T, gm(0, 2), Fraction(1, 2), 6)
        sub_poly_term(T, gm(1, 3), Fraction(1, 2), 6)
        # q^4: LLBB (8), BBLL (8), LB^3 (4 each -> 12), B^4 (12):
        sub_poly_term(T, expand_word("LLBB"), Fraction(8), 4)
        sub_poly_term(T, expand_word("BBLL"), Fraction(8), 4)
        for w in ["LBBB","BLBB","BBLB","BBBL"]:
            sub_poly_term(T, expand_word(w), Fraction(4), 4)
        sub_poly_term(T, expand_word("BBBB"), Fraction(8), 4)
        # q^5: LLBB(1), BBLL(1), LB^3(2 each):
        sub_poly_term(T, expand_word("LLBB"), Fraction(1), 5)
        sub_poly_term(T, expand_word("BBLL"), Fraction(1), 5)
        for w in ["LBBB","BLBB","BBLB","BBBL"]:
            sub_poly_term(T, expand_word(w), Fraction(1), 5)
        print("  AFTER MANUAL 6-LINE PEEL:")
        for d in range(3, max_d + 2):
            row = { "".join("Bd"[x] for x in k): str(v[d]) for k, v in sorted(T.items()) if d in v }
            if row:
                print(f"    q^{d}: {row}")
    else:
        for d in range(3, min(max_d + 1, 7)):
            row = { "".join("Bd"[x] for x in k): str(v[d]) for k, v in sorted(T.items()) if d in v }
            if row:
                print(f"  q^{d}: {row}")


def main():
    for nm, k1, W, k2 in [("P U L U P", "P", "L", "P"), ("P U LPL U P", "P", "LPL", "P"), ("P U eps U S", "P", "", "S"), ("P U LP U S", "P", "LP", "S"), ("S U P U S", "S", "P", "S")]:
        test_greedy_peel(nm, k1, W, k2)


if __name__ == "__main__":
    main()
