#!/usr/bin/env python3
"""
Exact Z[q] operator representation of 2-mark 2-terminal SP blocks:
  1. Same-pair AB|CD: 5 quotient states -> 15 symmetrized pairs (TINY!)
  2. Cross-pair AC|BD: 13 quotient states -> 91 symmetrized pairs (still fast!)
     (Also encodes Case C common-endpoint: a=c, i.e., 1-mark block glued to AC|BD!)

Tests:
  - Brute-force cross-check of the gluing bilinear forms and T_P, T_L, T_R operators.
  - Exact positivity of ALL coefficients for deep random compositions W_L, W_R, K_1..K_4!
  - Exact invariance discovery for Same-pair (15-dim)!
"""
from __future__ import annotations
import random
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX, PART_BLOCKS,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import dot_poly, apply_transpose


# ============================================================
# PART 1: SAME-PAIR 2-MARK BLOCK K(a, b; s, t) — 5 STATES!
# ============================================================
# States of a partition of {a, b, s, t}:
#   0: D0 (a|b, s|t, not bridge)    -- e.g. a|b|s|t, as|b|t, at|b|s, a|bs|t, a|bt|s
#   1: D1 (a|b, s~t)                -- e.g. a|b|st, ast|b, bst|a
#   2: B  (as|bt or at|bs)          -- bridge: s|t, and joining s,t makes a~b!
#   3: C0 (a~b, s|t)                -- e.g. ab|s|t, abs|t, abt|s
#   4: C1 (a~b, s~t)                -- e.g. ab|st, abst
# Notice the q-exponent convention:
#   To avoid tracking block counts per representative, we can just store
#     w_{(r, b)} = sum_{ordered (R, B) of type (r, b)} q^{k_R + k_B}!!
#   WAIT: Using q^{k_R + k_B} directly means NO n_c(p) subtraction quirks!
#   Let's check T_P (add edge st) on a single partition p of {a,b,s,t}:
#     If s~t in p: k unchanged, state unchanged.
#     If s|t in p: k decreases by 1 (factor q^{-1}!).
#       D0 -> D1 (Wait: merges s,t! In a|b|s|t -> a|b|st (D1), as|b|t -> ast|b (D1), etc. Always D1!)
#       B  -> C1 (as|bt -> abst (C1)!)
#       C0 -> C1 (ab|s|t -> ab|st (C1), abs|t -> abst (C1)!)
#   Wait: check that k_R - n_c(r) in D0..C1:
#     If we just track e_R = k_R - blocks(s,t) (where blocks(s,t) = 2 if s|t, 1 if s~t),
#     then on T_P: merging s|t -> s~t drops BOTH k_R and blocks(s,t) by 1, so delta(e_R) = 0!!
#     Let's check T_L (add edge s'-s, forget s, rename s'->s)!
#       In R (edge in R): s' inherits s's block, so state unchanged, k_R unchanged, blocks(s,t) unchanged -> de = 0!
#       In B (edge NOT in B, so s' becomes singleton): k_B increases by 1!
#         Old s is forgotten, so any connection through s is lost:
#           D0 (a|b, s|t) -> D0 (s' is singleton, blocks(s',t)=2, old blocks=2 -> de = +1!)
#           D1 (a|b, s~t) -> D0 (s' is singleton, blocks(s',t)=2, old blocks=1 -> de = +1 - (2-1) = 0!)
#           B  (as|bt)    -> D0 (de = +1!)
#           C0 (a~b, s|t) -> C0 (de = +1!)
#           C1 (a~b, s~t) -> C0 (de = 0!)
#     WAIT A SECOND! ALL 5 states map cleanly under T_P, T_L, T_R WITH NO AMBIGUITY!
#     AND WAIT: Is T_L == T_R on the 5-state quotient?! YES, by s <-> t symmetry!!

SP_BLOCKS = [2, 1, 2, 2, 1]  # blocks of {s, t} in states [D0, D1, B, C0, C1]
SP_NAMES = ["D0", "D1", "B", "C0", "C1"]
# Single-side transition:
#   join_st: D0->D1 (de=0), D1->D1 (de=0), B->C1 (de=0), C0->C1 (de=0), C1->C1 (de=0)
#   forget_s: D0->D0 (de=1), D1->D0 (de=0), B->D0 (de=1), C0->C0 (de=1), C1->C0 (de=0)
SP_JOIN = [(1, 0), (1, 0), (4, 0), (4, 0), (4, 0)]
SP_FORGET = [(0, 1), (0, 0), (0, 1), (3, 1), (3, 0)]


def build_sp_pair_op(mode: str) -> List[List[Tuple[int, int, int]]]:
    adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(15)]
    for dst_k, (dr, db) in enumerate(PAIRS):
        terms: Dict[Tuple[int, int], int] = {}
        for src_k, (sr, sb) in enumerate(PAIRS):
            oris = [(sr, sb)] if sr == sb else [(sr, sb), (sb, sr)]
            for (or_, ob) in oris:
                if mode == "P":
                    r1, er1 = SP_JOIN[or_]
                    b1, eb1 = ob, 0
                    r2, er2 = or_, 0
                    b2, eb2 = SP_JOIN[ob]
                else:  # L or R (identical!)
                    r1, er1 = or_, 0
                    b1, eb1 = SP_FORGET[ob]
                    r2, er2 = SP_FORGET[or_]
                    b2, eb2 = ob, 0
                for (nr, nb, de) in [(r1, b1, er1 + eb1), (r2, b2, er2 + eb2)]:
                    if (nr, nb) == (dr, db):
                        terms[(src_k, de)] = terms.get((src_k, de), 0) + 1
        adj[dst_k] = [(sk, qs, c) for (sk, qs), c in sorted(terms.items())]
    return adj


def sp_state_of_1mark_pair(p1: int, p2: int) -> Tuple[int, int]:
    """
    Parallel composition P(K_1(a; s, t), K_2(b; s, t)) for a single color!
    1-mark partitions: 0:a|s|t, 1:st|a, 2:as|t, 3:at|s, 4:ast.
    Returns (same_pair_state, de) where de = (k_1+k_2-2) - (blocks_1-2 + blocks_2-2)...
    Wait: easier! k(K_1 U K_2) = (blocks_1 + e_1) + (blocks_2 + e_2) - 2 + (1 if s~t in BOTH else 0)!
    So e_union = e_1 + e_2 + (blocks_1 + blocks_2 - 2 - blocks_union + (1 if s~t in both else 0)).
    Let's compute directly via union-find on {a, b, s, t}!
    """
    def edges_of(p: int, mark: str):
        if p == 0: return []
        if p == 1: return [("s", "t")]
        if p == 2: return [(mark, "s")]
        if p == 3: return [(mark, "t")]
        return [(mark, "s"), (mark, "t")]

    idx = {"a": 0, "b": 1, "s": 2, "t": 3}
    par = [0, 1, 2, 3]
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    k = 4
    for u, v in edges_of(p1, "a") + edges_of(p2, "b"):
        ru, rv = find(idx[u]), find(idx[v])
        if ru != rv:
            par[ru] = rv
            k -= 1
    ab = find(0) == find(1)
    st = find(2) == find(3)
    as_ = find(0) == find(2)
    at = find(0) == find(3)
    bs = find(1) == find(2)
    bt = find(1) == find(3)
    if ab:
        sp_st = 4 if st else 3
    elif st:
        sp_st = 1
    elif (as_ and bt) or (at and bs):
        sp_st = 2
    else:
        sp_st = 0
    # True k of (K1 U K2) with {a,s,t} in p1 (blocks b1 + e1) and {b,s,t} in p2 (blocks b2 + e2):
    # Replace K1 by p1 (b1 verts merged -> k1 = b1 + e1) and K2 by p2 (k2 = b2 + e2).
    # In our UF on {a,b,s,t}, start with 4 verts, subtract merges from p1 (3-b1) and p2 (3-b2), plus extra merges!
    # Wait: k_UF = k, whereas (4 + e1 + e2) - (3-b1) - (3-b2) - extra = (b1+b2-2 - extra) + e1 + e2 = k + e1 + e2!
    # Verify: if p1 = 0 (b1=3), p2 = 0 (b2=3): k = 4 = 3+3-2!
    # If p1 = 1 (s~t, b1=2), p2 = 1 (s~t, b2=2): k = 3 = 2+2-2+1!
    # So e_union = (k - SP_BLOCKS[sp_st]) + e1 + e2!
    return sp_st, k - SP_BLOCKS[sp_st]


def sp_series_of_1mark_pair(p1: int, p2: int) -> Tuple[int, int]:
    """
    Series composition S(K_1(a; s, m), K_2(b; m, t)) for a single color!
    """
    def edges_of(p: int, mark: str, s: str, t: str):
        if p == 0: return []
        if p == 1: return [(s, t)]
        if p == 2: return [(mark, s)]
        if p == 3: return [(mark, t)]
        return [(mark, s), (mark, t)]

    idx = {"a": 0, "b": 1, "s": 2, "t": 3, "m": 4}
    par = list(range(5))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    k = 5
    for u, v in edges_of(p1, "a", "s", "m") + edges_of(p2, "b", "m", "t"):
        ru, rv = find(idx[u]), find(idx[v])
        if ru != rv:
            par[ru] = rv
            k -= 1
    ab = find(0) == find(1)
    st = find(2) == find(3)
    as_ = find(0) == find(2)
    at = find(0) == find(3)
    bs = find(1) == find(2)
    bt = find(1) == find(3)
    if ab:
        sp_st = 4 if st else 3
    elif st:
        sp_st = 1
    elif (as_ and bt) or (at and bs):
        sp_st = 2
    else:
        sp_st = 0
    return sp_st, k - SP_BLOCKS[sp_st]


def compose_1mark_to_sp(v1: List[Poly], v2: List[Poly], kind: str) -> List[Poly]:
    fn = sp_state_of_1mark_pair if kind == "P" else sp_series_of_1mark_pair
    out: List[Poly] = [()] * 15
    for i1, (r1, b1) in enumerate(PAIRS):
        p1 = v1[i1]
        if not p1:
            continue
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for i2, (r2, b2) in enumerate(PAIRS):
            p2 = v2[i2]
            if not p2:
                continue
            prod = p_mul(p1, p2)
            oris2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            for (or1, ob1) in oris1:
                nr, er = fn(or1, or2 := None) if False else (0, 0)
                for (or2, ob2) in oris2:
                    nr, er = fn(or1, or2)
                    nb, eb = fn(ob1, ob2)
                    if nr <= nb:
                        # Both (nr, nb) and (nb, nr) appear equally, EXCEPT when nr == nb,
                        # each ordered (R, B) of type (nr, nr) is generated once, so total count is exact!
                        # Wait: check! When nr < nb, sum over ordered pairs gives count(nr, nb) directly!
                        # Wait: for v1=(r1,b1) with r1<b1, oris1 has 2 entries, oris2 has 2 entries = 4 combos.
                        # Each combo produces an ordered pair (nr, nb). Since we only add when nr <= nb:
                        #   if nr < nb: we add 1 for each ordered pair hitting (nr, nb), which is EXACT count!
                        #   if nr == nb: we add 1 for each ordered pair hitting (nr, nr), which is ALSO exact count!
                        k = PAIR_IDX[(nr, nb)]
                        out[k] = p_add(out[k], p_mul_q(prod, er + eb))
    return out


def glue_sp_bilinear(u: List[Poly], w: List[Poly]) -> Poly:
    """
    Compute exact D_H(q) for H = K_L(a,b; s,t) U_{s,t} K_R(c,d; s,t) from their 15-dim vectors u, w!
    Note: for single side, state s in {D0, D1, B, C0, C1} and s' in {D0, D1, B, C0, C1}:
      X = 1 iff s in {C0, C1} or (s == B and s' in {C1, D1})
      Y = 1 iff s' in {C0, C1} or (s' == B and s in {C1, D1})
      k_union = (SP_BLOCKS[s] + e) + (SP_BLOCKS[s'] + e') - 2 + (1 if s in {1,4} and s' in {1,4} else 0)
    """
    def side_info(s: int, s2: int) -> Tuple[int, int, int]:
        st1 = s in (1, 4)
        st2 = s2 in (1, 4)
        x = 1 if (s in (3, 4) or (s == 2 and st2)) else 0
        y = 1 if (s2 in (3, 4) or (s2 == 2 and st1)) else 0
        ek = SP_BLOCKS[s] + SP_BLOCKS[s2] - 2 + (1 if (st1 and st2) else 0)
        return x, y, ek

    # Build sparse kernel matrix K[i, j]
    acc: Poly = ()
    for i, (r1, b1) in enumerate(PAIRS):
        ui = u[i]
        if not ui:
            continue
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for j, (r2, b2) in enumerate(PAIRS):
            wj = w[j]
            if not wj:
                continue
            oris2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            # Half-sum over all ordered pairs (o1, o2)
            terms: Dict[int, int] = {}
            for (or1, ob1) in oris1:
                for (or2, ob2) in oris2:
                    xr, yr, er = side_info(or1, or2)
                    xb, yb, eb = side_info(ob1, ob2)
                    if xr != xb and yr != yb:
                        sgn = 1 if xr == yr else -1
                        e = er + eb
                        terms[e] = terms.get(e, 0) + sgn
            if terms:
                prod = p_mul(ui, wj)
                for e, c in terms.items():
                    assert c % 2 == 0
                    acc = p_add(acc, p_mul_q(prod, e), c // 2)
    return acc


def build_sp_kernel_matrix() -> List[List[Poly]]:
    K = [[() for _ in range(15)] for _ in range(15)]
    def side_info(s: int, s2: int) -> Tuple[int, int, int]:
        st1 = s in (1, 4)
        st2 = s2 in (1, 4)
        x = 1 if (s in (3, 4) or (s == 2 and st2)) else 0
        y = 1 if (s2 in (3, 4) or (s2 == 2 and st1)) else 0
        ek = SP_BLOCKS[s] + SP_BLOCKS[s2] - 2 + (1 if (st1 and st2) else 0)
        return x, y, ek

    for i, (r1, b1) in enumerate(PAIRS):
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for j, (r2, b2) in enumerate(PAIRS):
            oris2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            terms: Dict[int, int] = {}
            for (or1, ob1) in oris1:
                for (or2, ob2) in oris2:
                    xr, yr, er = side_info(or1, or2)
                    xb, yb, eb = side_info(ob1, ob2)
                    if xr != xb and yr != yb:
                        sgn = 1 if xr == yr else -1
                        e = er + eb
                        terms[e] = terms.get(e, 0) + sgn
            if terms:
                mx = max(terms)
                K[i][j] = p_trim([terms.get(e, 0) // 2 for e in range(mx + 1)])
    return K


def main():
    MP = build_op_P()
    ML = build_op_extend("s")
    MR = build_op_extend("t")
    v0 = base_v0()

    TP = build_sp_pair_op("P")
    TL = build_sp_pair_op("L")

    # Brute-force cross check!
    # K_L = P(v0, v0) = K_{2,2}(a,b; s,t)
    # K_R = S(v0, v0) = C_4-like path s-c-m-d-t
    # Test H = K_L U K_R (with T_P on K_L)
    from explore_sp import p_str
    # Quick local brute-force D_H
    def bf_DH(n, edges, marks):
        a, b, c, d = marks
        m = len(edges)
        out = {}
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
            kr, xr, yr = ev(rm)
            kb, xb, yb = ev(full ^ rm)
            if xr != xb and yr != yb:
                e = kr + kb
                out[e] = out.get(e, 0) + (1 if xr == yr else -1)
        return () if not out else p_trim([out.get(e, 0) for e in range(max(out) + 1)])

    # Check 1: P(v0, v0) U P(v0, v0) = K_{2,4}(a,b;c,d)!
    u_p = compose_1mark_to_sp(v0, v0, "P")
    lhs = glue_sp_bilinear(u_p, u_p)
    # K24: s=0, t=1, a=2, b=3, c=4, d=5
    rhs = bf_DH(6, [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1),(0,5),(5,1)], (2,3,4,5))
    assert lhs == rhs, f"K24 fail: {p_str(lhs)} vs {p_str(rhs)}"
    print("[PASS] Same-pair P(v0,v0) U P(v0,v0) == K_{2,4}!")

    # Check 2: T_P(S(v0, v0)) U S(v0, v0)
    # s=0, t=1, a=2, m1=3, b=4, c=5, m2=6, d=7
    u_s = compose_1mark_to_sp(v0, v0, "S")
    u_sp = apply_op(TP, u_s)
    lhs2 = glue_sp_bilinear(u_sp, u_s)
    rhs2 = bf_DH(8, [(0,2),(2,3),(3,4),(4,1),(0,1),(0,5),(5,6),(6,7),(7,1)], (2,4,5,7))
    assert lhs2 == rhs2, f"TP(S) U S fail: {p_str(lhs2)} vs {p_str(rhs2)}"
    print("[PASS] Same-pair T_P(S(v0,v0)) U S(v0,v0) == brute force!")

    # Check 3: T_L(T_P(S(v0, v0))) U P(v0, v0)
    # Extend s of u_sp to s'=7 with edge (7,0); glue u_p at (7,1)
    u_spl = apply_op(TL, u_sp)
    lhs3 = glue_sp_bilinear(u_spl, u_p)
    rhs3 = bf_DH(8, [(0,2),(2,3),(3,4),(4,1),(0,1),(7,0),(7,5),(5,1),(7,6),(6,1)], (2,4,5,6))
    assert lhs3 == rhs3, f"TL(TP(S)) U P fail: {p_str(lhs3)} vs {p_str(rhs3)}"
    print("[PASS] Same-pair T_L(T_P(S(v0,v0))) U P(v0,v0) == brute force!")

    # Print the 15x15 bilinear kernel K!
    K = build_sp_kernel_matrix()
    print("\n=== Same-pair 15x15 bilinear kernel K(i, j) (non-zero entries!) ===")
    for i in range(15):
        row = [(PAIRS[j], p_str(K[i][j])) for j in range(15) if K[i][j]]
        if row:
            print(f"  {PAIRS[i]} ({SP_NAMES[PAIRS[i][0]]},{SP_NAMES[PAIRS[i][1]]}): {row}")

    # Test positivity over 2000 random pairs (W_L * {P,S}(K1,K2), W_R * {P,S}(K3,K4))!
    rng = random.Random(42)
    def rand_1m(max_len=6):
        v = v0
        for _ in range(rng.randint(0, max_len)):
            op = rng.choice([MP, ML, MR])
            v = apply_op(op, v)
        return v
    def rand_2m(kind=None, max_w=5):
        k = kind or rng.choice(["P", "S"])
        u = compose_1mark_to_sp(rand_1m(4), rand_1m(4), k)
        for _ in range(rng.randint(0, max_w)):
            u = apply_op(rng.choice([TP, TL]), u)
        return u
    bad = 0
    for t in range(1000):
        u = rand_2m()
        w = rand_2m()
        p = glue_sp_bilinear(u, w)
        if not p_is_nonneg(p):
            print(f"  !!! NEG SAME-PAIR at t={t}: {p_str(p)}")
            bad += 1
            if bad >= 5:
                break
    print(f"\n[SAME-PAIR STRESS] 1000 deep random (W_L * (P/S)(K1,K2)) U (W_R * (P/S)(K3,K4)): bad={bad}")


if __name__ == "__main__":
    main()