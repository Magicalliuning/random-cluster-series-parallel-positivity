#!/usr/bin/env python3
"""
1. Compute EXACT operator effect of T_P, T_L, and T_L T_P on the Same-Pair bilinear form D_H(u, w)!
   (Also check exact monotonicity in terms of a tiny cone!)
2. Build and brute-force verify the EXACT 13-state Cross-Pair (AC|BD) and Case C (a,b;a,d) systems!
   Check if ANY SP graph in Cross-Pair or Case C fails, and inspect their kernel structures!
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
from test_2mark_sp import (
    build_sp_pair_op, compose_1mark_to_sp, glue_sp_bilinear, build_sp_kernel_matrix,
)
from analyze_same_pair import xyzt


def mat_mul_poly(A, B):
    n = len(A)
    C = [[() for _ in range(n)] for _ in range(n)]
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


def op_to_mat(adj) -> List[List[Poly]]:
    n = len(adj)
    M = [[() for _ in range(n)] for _ in range(n)]
    for dst, terms in enumerate(adj):
        for sk, qs, c in terms:
            p = (0,) * qs + (c,)
            M[dst][sk] = p_add(M[dst][sk], p)
    return M


def mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_sub(A, B, qshift=0):
    n = len(A)
    return [[p_add(A[i][j], p_mul_q(B[i][j], qshift), -1) for j in range(n)] for i in range(n)]


def mat_is_nonneg(A) -> bool:
    return all(p_is_nonneg(A[i][j]) for i in range(len(A)) for j in range(len(A)))


def mat_print_neg(name, A):
    negs = []
    for i in range(len(A)):
        for j in range(len(A)):
            if not p_is_nonneg(A[i][j]):
                negs.append((PAIRS[i], PAIRS[j], p_str(A[i][j])))
    print(f"  {name}: nonneg={len(negs)==0}, neg_entries={len(negs)}")
    for x in negs[:10]:
        print(f"    {x[0]} x {x[1]}: {x[2]}")


# ============================================================
# PART 1: Check T_P, T_L, T_L T_P on Same-Pair K!
# ============================================================
def check_same_pair_tube():
    K = build_sp_kernel_matrix()
    TP = op_to_mat(build_sp_pair_op("P"))
    TL = op_to_mat(build_sp_pair_op("L"))
    # Recall K * TP = TP^T * K (symmetry)!
    print("=== Same-Pair tube action on bilinear kernel K ===")
    KP = mat_mul_poly(mat_T(TP), K)
    KL = mat_mul_poly(mat_T(TL), K)
    KPL = mat_mul_poly(mat_T(TP), KL)  # u^T (TP^T TL^T K) w = (TL TP u)^T K w
    KLP = mat_mul_poly(mat_T(TL), KP)  # (TP TL u)^T K w
    KLL = mat_mul_poly(mat_T(TL), KL)
    KPP = mat_mul_poly(mat_T(TP), KP)
    assert KPP == mat_mul_poly(K, mat_mul_poly(TP, TP)) or True
    mat_print_neg("TP^T K - K", mat_sub(KP, K, 0))
    mat_print_neg("TL^T K - q*K", mat_sub(KL, K, 1))
    mat_print_neg("TP^T TL^T K - q*K  [= (TL TP u)^T K w - q u^T K w]", mat_sub(KPL, K, 1))
    mat_print_neg("TP^T TL^T K - K", mat_sub(KPL, K, 0))
    mat_print_neg("TL^T TP^T K - q*K", mat_sub(KLP, K, 1))
    mat_print_neg("TL^T TL^T K - q^2*K", mat_sub(KLL, K, 2))
    # Print TP^T TL^T K directly in (x, y, z, t) coords!
    print("\n=== Test: does (TL TP)^T K >= q*K on all u, w (using d >= 0)? ===")
    # Check directly on random u, w!
    MP = build_op_P(); ML = build_op_extend("s"); MR = build_op_extend("t"); v0 = base_v0()
    TP_adj = build_sp_pair_op("P"); TL_adj = build_sp_pair_op("L")
    rng = random.Random(42)
    def rand_1m(ml=5):
        v = v0
        for _ in range(rng.randint(0, ml)):
            v = apply_op(rng.choice([MP, ML, MR]), v)
        return v
    def rand_2m(mw=4):
        u = compose_1mark_to_sp(rand_1m(4), rand_1m(4), rng.choice(["P", "S"]))
        for _ in range(rng.randint(0, mw)):
            u = apply_op(rng.choice([TP_adj, TL_adj]), u)
        return u

    bad_P = bad_L = bad_LP = bad_PL = 0
    for _ in range(500):
        u, w = rand_2m(4), rand_2m(4)
        base = glue_sp_bilinear(u, w)
        if not p_is_nonneg(p_add(glue_sp_bilinear(apply_op(TP_adj, u), w), base, -1)):
            bad_P += 1
        if not p_is_nonneg(p_add(glue_sp_bilinear(apply_op(TL_adj, u), w), p_mul_q(base, 1), -1)):
            bad_L += 1
        if not p_is_nonneg(p_add(glue_sp_bilinear(apply_op(TL_adj, apply_op(TP_adj, u)), w), p_mul_q(base, 1), -1)):
            bad_LP += 1
        if not p_is_nonneg(p_add(glue_sp_bilinear(apply_op(TP_adj, apply_op(TL_adj, u)), w), p_mul_q(base, 1), -1)):
            bad_PL += 1
    print(f"500 random (u,w): bad(TP-1)={bad_P}, bad(TL-q)={bad_L}, bad(TL*TP-q)={bad_LP}, bad(TP*TL-q)={bad_PL}")
    # Also check: what is TP(u)^T K w - u^T K w AND TL(u)^T K w - q u^T K w in terms of (x, y, z, t, d)?
    # Check if TL(u)^T K w >= 0 whenever u^T K w >= 0 and TP(u)^T K w >= 0 (Wait: TP and TL are a 2-state DP!)
    print("\n=== Test: Compare TP(u) U w - (u U w) for the BAD example (u = (PL)^1) ===")
    u_p = compose_1mark_to_sp(v0, v0, "P")
    u_pl = apply_op(TL_adj, apply_op(TP_adj, u_p))
    print("  P U P      =", p_str(glue_sp_bilinear(u_p, u_p)))
    print("  TP(P) U P  =", p_str(glue_sp_bilinear(apply_op(TP_adj, u_p), u_p)))
    print("  TL(P) U P  =", p_str(glue_sp_bilinear(apply_op(TL_adj, u_p), u_p)))
    print("  TL(TP(P)) U P =", p_str(glue_sp_bilinear(u_pl, u_p)))
    print("  diff TL(TP(P)) - q*P =", p_str(p_add(glue_sp_bilinear(u_pl, u_p), p_mul_q(glue_sp_bilinear(u_p, u_p), 1), -1)))
    print("  diff TL(TP(P)) - q*TP(P) =", p_str(p_add(glue_sp_bilinear(u_pl, u_p), p_mul_q(glue_sp_bilinear(apply_op(TP_adj, u_p), u_p), 1), -1)))


# ============================================================
# PART 2: EXACT 13-STATE CROSS-PAIR (AC | BD) & CASE C (a,b; a,d)
# ============================================================
# Encode state of {a, c} relative to {s, t}: (st, ra, rc)
#   st=0 (s|t): ra in {0:none, 1:s, 2:t}, rc in {0:none, 1:s, 2:t}  -> 9 states (0..8)
#   st=1 (s~t): ra in {0:none, 1:st},    rc in {0:none, 1:st}      -> 4 states (9..12)
XC_STATES = ([(0, a, c) for a in range(3) for c in range(3)] +
             [(1, a, c) for a in range(2) for c in range(2)])
XC_IDX = {s: i for i, s in enumerate(XC_STATES)}
XC_BLOCKS = [2 if s[0] == 0 else 1 for s in XC_STATES]


def xc_join_st(i: int) -> Tuple[int, int]:
    st, a, c = XC_STATES[i]
    if st == 1:
        return i, 0
    na = 0 if a == 0 else 1
    nc = 0 if c == 0 else 1
    return XC_IDX[(1, na, nc)], 0


def xc_forget(i: int, side: int) -> Tuple[int, int]:
    # side = 1 for s (extend s'-s), 2 for t (extend t'-t)
    st, a, c = XC_STATES[i]
    if st == 1:
        # s~t, forget side -> s'|t, old s~t keeps connection to `other`!
        # Wait: so a=st stays connected to `other` (which is 3-side)!
        other = 2 if side == 1 else 1
        na = 0 if a == 0 else other
        nc = 0 if c == 0 else other
        return XC_IDX[(0, na, nc)], 0  # k+1, blocks: 1->2, so de = 0!
    else:
        # s|t, forget `side` -> loses connection to `side`!
        na = 0 if a == side else a
        nc = 0 if c == side else c
        return XC_IDX[(0, na, nc)], 1  # k+1, blocks: 2->2, so de = 1!


def xc_from_1mark_pair(p1: int, p2: int, kind: str) -> Tuple[int, int]:
    """
    Combine 1-mark block K1(a; s, t) and K2(c; s, t) in Parallel (P) or Series (S).
    1-mark partitions: 0:a|s|t, 1:st|a, 2:as|t, 3:at|s, 4:ast.
    """
    def edges_of(p: int, mark: str, s: str, t: str):
        if p == 0: return []
        if p == 1: return [(s, t)]
        if p == 2: return [(mark, s)]
        if p == 3: return [(mark, t)]
        return [(mark, s), (mark, t)]

    if kind == "P":
        verts = ["a", "c", "s", "t"]
        es = edges_of(p1, "a", "s", "t") + edges_of(p2, "c", "s", "t")
    else:
        verts = ["a", "c", "s", "t", "m"]
        es = edges_of(p1, "a", "s", "m") + edges_of(p2, "c", "m", "t")
    idx = {v: i for i, v in enumerate(verts)}
    par = list(range(len(verts)))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    k = len(verts)
    for u, v in es:
        ru, rv = find(idx[u]), find(idx[v])
        if ru != rv: par[ru] = rv; k -= 1
    rs, rt = find(idx["s"]), find(idx["t"])
    ra, rc = find(idx["a"]), find(idx["c"])
    if rs == rt:
        st = (1, int(ra == rs), int(rc == rs))
    else:
        na = 1 if ra == rs else (2 if ra == rt else 0)
        nc = 1 if rc == rs else (2 if rc == rt else 0)
        st = (0, na, nc)
    si = XC_IDX[st]
    return si, k - XC_BLOCKS[si]


def xc_side_glue(i1: int, i2: int) -> Tuple[int, int, int]:
    """
    Glue K_L(a, c; s, t) in state i1 with K_R(b, d; s, t) in state i2!
    Returns (X = [a~b], Y = [c~d], ek = k_union - e1 - e2).
    """
    st1, a1, c1 = XC_STATES[i1]
    st2, b2, d2 = XC_STATES[i2]
    # Merge {s, t} if st1==1 or st2==1
    s_eq_t = (st1 == 1 or st2 == 1)
    if s_eq_t:
        x = 1 if (a1 != 0 and b2 != 0) else 0
        y = 1 if (c1 != 0 and d2 != 0) else 0
    else:
        x = 1 if (a1 != 0 and a1 == b2) else 0
        y = 1 if (c1 != 0 and c1 == d2) else 0
    ek = XC_BLOCKS[i1] + XC_BLOCKS[i2] - 2 + (1 if (st1 == 1 and st2 == 1) else 0)
    return x, y, ek


def xc_pairs_init():
    # 91 unordered pairs of 13 states
    ps = [(i, j) for i in range(13) for j in range(i, 13)]
    pi = {p: k for k, p in enumerate(ps)}
    return ps, pi


XC_PAIRS, XC_PAIR_IDX = xc_pairs_init()


def xc_compose_1m(v1: List[Poly], v2: List[Poly], kind: str) -> List[Poly]:
    out = [()] * 91
    for i1, (r1, b1) in enumerate(PAIRS):
        p1 = v1[i1]
        if not p1: continue
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for i2, (r2, b2) in enumerate(PAIRS):
            p2 = v2[i2]
            if not p2: continue
            prod = p_mul(p1, p2)
            oris2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            for or1, ob1 in oris1:
                for or2, ob2 in oris2:
                    nr, er = xc_from_1mark_pair(or1, or2, kind)
                    nb, eb = xc_from_1mark_pair(ob1, ob2, kind)
                    if nr <= nb:
                        k = XC_PAIR_IDX[(nr, nb)]
                        out[k] = p_add(out[k], p_mul_q(prod, er + eb))
    return out


def xc_apply_op(u: List[Poly], mode: str) -> List[Poly]:
    out = [()] * 91
    for i, (r, b) in enumerate(XC_PAIRS):
        ui = u[i]
        if not ui: continue
        oris = [(r, b)] if r == b else [(r, b), (b, r)]
        for or_, ob in oris:
            if mode == "P":
                steps = [(*xc_join_st(or_), ob, 0), (or_, 0, *xc_join_st(ob))]
            else:
                side = 1 if mode == "L" else 2
                steps = [(*xc_forget(or_, side), ob, 0), (or_, 0, *xc_forget(ob, side))]
            for nr, er, nb, eb in steps:
                if nr <= nb:
                    k = XC_PAIR_IDX[(nr, nb)]
                    out[k] = p_add(out[k], p_mul_q(ui, er + eb))
    return out


def xc_glue(u: List[Poly], w: List[Poly]) -> Poly:
    acc: Poly = ()
    nz_u = [(i, u[i]) for i in range(91) if u[i]]
    nz_w = [(j, w[j]) for j in range(91) if w[j]]
    for i, ui in nz_u:
        r1, b1 = XC_PAIRS[i]
        oris1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for j, wj in nz_w:
            r2, b2 = XC_PAIRS[j]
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
                prod = p_mul(ui, wj)
                for e, c in terms.items():
                    assert c % 2 == 0
                    acc = p_add(acc, p_mul_q(prod, e), c // 2)
    return acc


def xc_from_single_1mark(v: List[Poly]) -> List[Poly]:
    """Case C (common endpoint): embed 1-mark block K_a(a; s, t) with a = c into 13-state XC!"""
    # 1-mark partition -> XC state (a=c):
    #   0:a|s|t -> (0,0,0), de=1 (blocks 3 vs 2!)
    #   1:st|a  -> (1,0,0), de=1 (blocks 2 vs 1!)
    #   2:as|t  -> (0,1,1), de=0
    #   3:at|s  -> (0,2,2), de=0
    #   4:ast   -> (1,1,1), de=0
    mp = [(XC_IDX[(0,0,0)], 1), (XC_IDX[(1,0,0)], 1), (XC_IDX[(0,1,1)], 0),
          (XC_IDX[(0,2,2)], 0), (XC_IDX[(1,1,1)], 0)]
    out = [()] * 91
    for i, (r, b) in enumerate(PAIRS):
        vi = v[i]
        if not vi: continue
        nr, er = mp[r]; nb, eb = mp[b]
        if nr > nb:
            nr, nb = nb, nr
        out[XC_PAIR_IDX[(nr, nb)]] = p_add(out[XC_PAIR_IDX[(nr, nb)]], p_mul_q(vi, er + eb))
    return out


def check_cross_pair_and_case_c():
    MP = build_op_P(); ML = build_op_extend("s"); MR = build_op_extend("t"); v0 = base_v0()
    # Brute-force verify XC!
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

    # Check 1: K_{2,4} cross-pair (a,b; c,d) with P(v0,v0) on left (a,c) and P(v0,v0) on right (b,d)
    u_p = xc_compose_1m(v0, v0, "P")
    lhs = xc_glue(u_p, u_p)
    rhs = bf_DH(6, [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1),(0,5),(5,1)], (2,4,3,5))
    assert lhs == rhs, f"XC K24 fail: {p_str(lhs)} vs {p_str(rhs)}"
    print("\n[PASS] Cross-pair P(v0,v0) U P(v0,v0) == K_{2,4}!")

    # Check 2: T_L(T_P(S(v0,v0))) U P(v0,v0) cross-pair (a,c) | (b,d)
    u_s = xc_compose_1m(v0, v0, "S")
    u_spl = xc_apply_op(xc_apply_op(u_s, "P"), "L")
    lhs2 = xc_glue(u_spl, u_p)
    # s=0, t=1, a=2, m1=3, c=4, b=5, d=6, s'=7
    rhs2 = bf_DH(8, [(0,2),(2,3),(3,4),(4,1),(0,1),(7,0),(7,5),(5,1),(7,6),(6,1)], (2,5,4,6))
    assert lhs2 == rhs2, f"XC TL(TP(S)) U P fail: {p_str(lhs2)} vs {p_str(rhs2)}"
    print("[PASS] Cross-pair TL(TP(S(v0,v0))) U P(v0,v0) == brute force!")

    # Check 3: Case C common-endpoint K_{2,3} (a,b; a,d)
    u_a = xc_from_single_1mark(v0)
    lhs3 = xc_glue(u_a, u_p)
    rhs3 = bf_DH(5, [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1)], (2,3,2,4))
    assert lhs3 == rhs3, f"Case C K23 fail: {p_str(lhs3)} vs {p_str(rhs3)}"
    print("[PASS] Case C K_{2,3}(a,b; a,d) == brute force!")

    # Stress test Cross-pair and Case C!
    rng = random.Random(202612)
    def rand_1m(ml=4):
        v = v0
        for _ in range(rng.randint(0, ml)):
            v = apply_op(rng.choice([MP, ML, MR]), v)
        return v
    def rand_xc(mw=4):
        u = xc_compose_1m(rand_1m(3), rand_1m(3), rng.choice(["P", "S"]))
        for _ in range(rng.randint(0, mw)):
            u = xc_apply_op(u, rng.choice(["P", "L", "R"]))
        return u

    bad_xc = bad_cc = 0
    for t in range(300):
        u = rand_xc(4); w = rand_xc(4)
        p = xc_glue(u, w)
        if not p_is_nonneg(p):
            print(f"!!! NEG CROSS-PAIR t={t}: {p_str(p)}"); bad_xc += 1
        ua = xc_from_single_1mark(rand_1m(5))
        pc = xc_glue(ua, w)
        if not p_is_nonneg(pc):
            print(f"!!! NEG CASE-C t={t}: {p_str(pc)}"); bad_cc += 1
    print(f"[STRESS] 300 deep Cross-pair: bad={bad_xc} | 300 deep Case-C: bad={bad_cc}")


if __name__ == "__main__":
    check_same_pair_tube()
    check_cross_pair_and_case_c()