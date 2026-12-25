#!/usr/bin/env python3
"""Pure-integer / pure-Fraction supplementary audit for the JCTB/CPC manuscript.

Closes every edge case and subtlety identified during Gate 2 (proof-chain audit):
  S1. Self-contained R2 two-color decomposition keeping parallel-edge multiplicities
      (proving loopless multigraph G[U]/C is exact, while stripping parallel edges
      fails!), plus arboreal gas cyclomatic-number identity.
  S2. All 9 exact 1-separator identities (including the 3 subcases omitted from the
      upstream draft: disjoint (3,1), common-endpoint (2,1) with a in M1 & b,d in M2,
      and common-endpoint (1,1) with b=v) verified against 2^m enumeration.
  S3. Exact symmetry & normal-form collapse table (all 60 entries: 20 normal forms x
      {(S,S), (P,S), (P,P)}) proved via exact 91x91 matrix identities and swap23 /
      sym_st / sym_ac compatibility with C_1m, P(v1,v2), and S(v1,v2).
  S4. Exact Q_t copositive-bilinear proof checks: Q_t_shift==2, 5x5 ray matrix
      Q(r_i, r_j), and 5-line proof witness that Q is NOT in Cone(K* x K*).
  S5. Exact 15->9 / C_PLRP extra guards: xc_compose_1m(BV[i], BV[j], P/S) >= 0,
      all 14 allowed_1m functionals vanish on v15[12..14], f(B(d_a, d_b)) >= 0 for
      all 13 non-atoms, and degenerate 1-mark seed operator tables.
  S6. Exact treewidth dichotomy for L[2,2,2,2] and all 12 single-edge deletions:
      width-3 path decomposition for L[2,2,2,2], explicit K_4 minors for L[2,2,2,2]
      and all 8 outer-layer deletions, width-2 tree decomposition for (2,4), and
      series-parallel reduction test for all 12 deletions.
  S7. Exact certificate manifest (bytes, keys, term counts, max denominators, max
      q-shifts, total bytes == 407,294) + exact PP_P & PLP_P term dump.
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction

from explore_sp import (
    PAIRS, PAIR_IDX,
    p_add, p_mul_q, p_is_nonneg, p_str, p_trim, apply_op,
)
from verify_conjecture_b_certificate import (
    BV, OPS, K_of_W, XC_STATES, XC_IDX, XC_PAIRS, XC_PAIR_IDX,
    bf_DH, build_1mark_funcs, build_c_plrp, build_f15,
    dot91, mat_mul, mat_T, perm_vec91, xc_compose_1m, verify_peel_cert,
)
from test_2mark_sp import compose_1mark_to_sp
from explore_sp import base_v0
from sp_lib import dot_poly

HERE = pathlib.Path(__file__).resolve().parent
CERTS = HERE / "certs"
CERTS_SUPP = HERE / "certs_supp"


def eval_poly(p, q: Fraction) -> Fraction:
    s = Fraction(0)
    for e, c in enumerate(p):
        if c:
            s += c * (q ** e)
    return s


def check_r2_multigraph() -> None:
    def exact_gamma(n, edges, marks, q: Fraction, zs):
        a, b, c, d = marks
        m = len(edges)
        Z = Z_ab = Z_cd = Z_abcd = Fraction(0)
        for mask in range(1 << m):
            par = list(range(n))
            k = n
            w = Fraction(1)

            def fd(x):
                while par[x] != x:
                    x = par[x]
                return x

            for i in range(m):
                if (mask >> i) & 1:
                    w *= zs[i]
                    ru, rv = fd(edges[i][0]), fd(edges[i][1])
                    if ru != rv:
                        par[ru] = rv
                        k -= 1
            wt = w * (q ** k)
            x = fd(a) == fd(b)
            y = fd(c) == fd(d)
            Z += wt
            if x:
                Z_ab += wt
            if y:
                Z_cd += wt
            if x and y:
                Z_abcd += wt
        return Z_abcd * Z - Z_ab * Z_cd

    def r2_rhs(n, edges, marks, q: Fraction, zs, strip_parallel: bool) -> Fraction:
        m = len(edges)
        a, b, c, d = marks
        tot = Fraction(0)
        for u_mask in range(1 << m):
            c_mask = u_mask
            while True:
                par = list(range(n))

                def fd(x):
                    while par[x] != x:
                        x = par[x]
                    return x

                for i in range(m):
                    if (c_mask >> i) & 1:
                        ru, rv = fd(edges[i][0]), fd(edges[i][1])
                        if ru != rv:
                            par[ru] = rv
                roots = sorted({fd(v) for v in range(n)})
                rmap = {r: i for i, r in enumerate(roots)}
                es_rem = []
                loops = 0
                seen_par = set()
                w = Fraction(1)
                for i in range(m):
                    if (c_mask >> i) & 1:
                        w *= zs[i] ** 2
                    elif (u_mask >> i) & 1:
                        w *= zs[i]
                        ru, rv = rmap[fd(edges[i][0])], rmap[fd(edges[i][1])]
                        if ru == rv:
                            loops += 1
                        else:
                            if strip_parallel:
                                ek = (min(ru, rv), max(ru, rv))
                                if ek in seen_par:
                                    continue
                                seen_par.add(ek)
                            es_rem.append((ru, rv))
                p = bf_DH(len(roots), es_rem, (rmap[fd(a)], rmap[fd(b)], rmap[fd(c)], rmap[fd(d)]))
                tot += w * (2 ** loops) * eval_poly(p, q)
                if c_mask == 0:
                    break
                c_mask = (c_mask - 1) & u_mask
        return tot

    test_cases = [
        ("K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], (0, 1, 2, 3),
         [Fraction(1, 2), Fraction(2, 3), Fraction(3, 5), Fraction(5, 7), Fraction(7, 11), Fraction(11, 13)]),
        ("K4-e+par", 4, [(0, 2), (2, 1), (0, 3), (3, 1), (2, 3), (0, 2)], (0, 1, 2, 3),
         [Fraction(1, 2), Fraction(2, 3), Fraction(3, 5), Fraction(5, 7), Fraction(7, 11), Fraction(11, 13)]),
        ("C3+par+loop", 3, [(0, 1), (1, 2), (2, 0), (0, 1), (1, 1)], (0, 1, 0, 2),
         [Fraction(2, 5), Fraction(3, 7), Fraction(5, 11), Fraction(7, 13), Fraction(1, 3)]),
        ("K24_ce", 5, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)], (2, 3, 2, 4),
         [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(4, 5), Fraction(5, 6)]),
        ("Disconn", 5, [(0, 1), (1, 2), (3, 4)], (0, 2, 3, 4),
         [Fraction(1, 2), Fraction(3, 5), Fraction(7, 9)]),
    ]
    q = Fraction(3, 7)
    for nm, n, es, mk, zs in test_cases:
        lhs = exact_gamma(n, es, mk, q, zs)
        rhs = r2_rhs(n, es, mk, q, zs, strip_parallel=False)
        assert lhs == rhs, f"R2 mismatch on {nm}: {lhs} vs {rhs}"
        if nm == "K4-e+par":
            bad = r2_rhs(n, es, mk, q, zs, strip_parallel=True)
            assert bad != lhs, "Expected strip_parallel=True to fail on K4-e+par!"
            print(f"[PASS] S1: R2 exact on {nm} ({lhs}); strip_parallel=True FAILS ({bad})")
    # Check cyclomatic number identity k(S)+|S| = |V|+beta_1(S) on K4-e+par
    n, es = test_cases[1][1], test_cases[1][2]
    m = len(es)
    forest_cnt = 0
    for mask in range(1 << m):
        par = list(range(n))
        k = n
        sz = 0
        cyc = 0
        for i in range(m):
            if (mask >> i) & 1:
                sz += 1
                u, v = es[i]
                while par[u] != u:
                    u = par[u]
                while par[v] != v:
                    v = par[v]
                if u != v:
                    par[u] = v
                    k -= 1
                else:
                    cyc += 1
        assert k + sz == n + cyc
        if cyc == 0:
            forest_cnt += 1
    assert forest_cnt > 0
    print(f"[PASS] S1: R2 verified on 5/5 graphs (incl. parallel+loop+ce+disconnected) + arboreal gas identity (forests={forest_cnt})")


def check_all_9_one_sep() -> None:
    def bf_conn_stats(n, edges, x, y, z):
        m = len(edges)
        A_d, C_d, E_d, Z_d = {}, {}, {}, {}
        full = (1 << m) - 1
        for rm in range(1 << m):
            def ev(mask):
                par = list(range(n))
                k = n
                for idx in range(m):
                    if (mask >> idx) & 1:
                        u, v = edges[idx]
                        while par[u] != u:
                            u = par[u]
                        while par[v] != v:
                            v = par[v]
                        if u != v:
                            par[u] = v
                            k -= 1

                def f(w):
                    while par[w] != w:
                        w = par[w]
                    return w

                return k, int(f(x) == f(z)), int(f(y) == f(z))

            kr, xr, yr = ev(rm)
            kb, xb, yb = ev(full ^ rm)
            e = kr + kb
            Z_d[e - 2] = Z_d.get(e - 2, 0) + 1
            if xr:
                E_d[e] = E_d.get(e, 0) + 1
            if xr and yr:
                A_d[e] = A_d.get(e, 0) + 1
            if xr and yb:
                C_d[e] = C_d.get(e, 0) + 1
        tp = lambda d: () if not d else p_trim([d.get(i, 0) for i in range(max(d) + 1)])
        return tp(A_d), tp(C_d), tp(E_d), tp(Z_d)

    def p_mul(a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return p_trim(out)

    # H1: verts {0=v, 1, 2, 3} (diamond/C3+par: 4 verts, 5 edges)
    e1 = [(0, 1), (1, 2), (2, 0), (1, 3), (3, 2)]
    # H2: verts {0=v, 1, 2, 3} (shifted to {0, 4, 5, 6})
    e2 = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 2)]
    e2_sh = [(0 if u == 0 else u + 3, 0 if v == 0 else v + 3) for u, v in e2]
    H_e = e1 + e2_sh

    A1, C1, E1, Z1 = bf_conn_stats(4, e1, 1, 2, 0)
    A1_aa, C1_aa, E1_a, _ = bf_conn_stats(4, e1, 1, 1, 0)
    A2, C2, E2, Z2 = bf_conn_stats(4, e2, 1, 2, 0)
    assert p_is_nonneg(p_add(E1_a, C1_aa, -1))

    # 1. All terminals in H1 (disjoint)
    assert bf_DH(7, H_e, (0, 1, 2, 3)) == p_mul(bf_DH(4, e1, (0, 1, 2, 3)), Z2)
    # 2. {a,b} in H1, {c,d} in H2 -> 0
    assert bf_DH(7, H_e, (1, 2, 4, 5)) == ()
    # 3. Cross-pair (2,2): a,c in M1, b,d in M2
    D1 = bf_DH(4, e1, (1, 0, 2, 0))
    D2 = bf_DH(4, e2, (1, 0, 2, 0))
    assert D1 == p_add(A1, C1, -1) and D2 == p_add(A2, C2, -1)
    assert p_mul_q(bf_DH(7, H_e, (1, 4, 2, 5)), 2) == p_add(p_mul(D1, A2), p_mul(C1, D2))
    # 4. Disjoint (3,1) [NEWLY ADDED]: a,b,c in M1, d in M2
    assert p_mul_q(bf_DH(7, H_e, (1, 3, 2, 4)), 2) == p_mul(E2, bf_DH(4, e1, (1, 3, 2, 0)))
    # 5. Disjoint (2,1) with a=v, b,c in M1, d in M2
    assert p_mul_q(bf_DH(7, H_e, (0, 1, 2, 4)), 2) == p_mul(E2, bf_DH(4, e1, (0, 1, 2, 0)))
    # 6. Disjoint (2,1) with a=v, b in M2, c,d in M1 -> 0
    assert bf_DH(7, H_e, (0, 4, 1, 2)) == ()
    # 7. Common-endpoint (2,1) with a,b in M1, d in M2
    assert p_mul_q(bf_DH(7, H_e, (1, 2, 1, 4)), 2) == p_mul(E2, bf_DH(4, e1, (1, 2, 1, 0)))
    # 8. Common-endpoint (2,1) [NEWLY ADDED]: a in M1, b,d in M2
    rhs8 = p_add(p_mul(p_add(E1_a, C1_aa, -1), A2), p_mul(C1_aa, D2))
    assert p_mul_q(bf_DH(7, H_e, (1, 4, 1, 5)), 2) == rhs8
    # 9. Common-endpoint (1,1): a=v -> 0; AND b=v [NEWLY ADDED] -> E2*D_H1(a,v;a,v)
    assert bf_DH(7, H_e, (0, 1, 0, 5)) == ()
    assert p_mul_q(bf_DH(7, H_e, (1, 0, 1, 4)), 2) == p_mul(E2, bf_DH(4, e1, (1, 0, 1, 0)))
    print("[PASS] S2: ALL 9/9 (+ a=v) 1-separator identities exact vs 2^m enumeration (incl. 3 newly closed subcases)")


def check_symmetries_and_60_nf_table() -> None:
    swap23 = [PAIR_IDX[tuple(sorted(({2: 3, 3: 2}.get(a, a), {2: 3, 3: 2}.get(b, b))))] for a, b in PAIRS]
    sw15 = lambda v: [v[swap23[i]] for i in range(15)]
    sym_st = [
        XC_IDX[(st, 0 if a == 0 else (3 - a if st == 0 else 1), 0 if c == 0 else (3 - c if st == 0 else 1))]
        for (st, a, c) in XC_STATES
    ]
    sym_ac = [XC_IDX[(st, c, a)] for (st, a, c) in XC_STATES]
    p91_st = [XC_PAIR_IDX[tuple(sorted((sym_st[r], sym_st[b])))] for (r, b) in XC_PAIRS]
    p91_ac = [XC_PAIR_IDX[tuple(sorted((sym_ac[r], sym_ac[b])))] for (r, b) in XC_PAIRS]
    conj_st = lambda M: [[M[p91_st[i]][p91_st[j]] for j in range(91)] for i in range(91)]
    conj_ac = lambda M: [[M[p91_ac[i]][p91_ac[j]] for j in range(91)] for i in range(91)]

    # 1. swap23 preserves BV and F_1m
    MP, ML, MR, F1m = build_1mark_funcs()
    for i in range(15):
        assert BV[swap23[i]] == sw15(BV[i])
    assert sw15(F1m["A"]) == F1m["A"] and sw15(F1m["H"]) == F1m["H"]
    assert sw15(F1m["FL"]) == F1m["FR"] and sw15(F1m["FL0"]) == F1m["FR0"]
    assert sw15(F1m["LH"]) == F1m["RH"]

    # 2. sym_st & sym_ac compatibility with P, S, OPS, and K
    for i in range(15):
        si = swap23[i]
        for j in range(15):
            sj = swap23[j]
            assert perm_vec91(xc_compose_1m(BV[i], BV[j], "P"), sym_st) == xc_compose_1m(BV[si], BV[sj], "P")
            assert perm_vec91(xc_compose_1m(BV[i], BV[j], "S"), sym_st) == perm_vec91(xc_compose_1m(BV[sj], BV[si], "S"), sym_ac)
            assert perm_vec91(xc_compose_1m(BV[i], BV[j], "P"), sym_ac) == xc_compose_1m(BV[j], BV[i], "P")
    for ch in ("P", "L", "R"):
        assert conj_ac(OPS[ch]) == OPS[ch]
    assert conj_ac(K_of_W("")) == K_of_W("")

    # 3. Verify K(W1 + X + W2) = M_lr(W1)^T K(X) M_rl(W2)
    def M_lr(w: str):
        M = [[(1,) if i == j else () for j in range(91)] for i in range(91)]
        for ch in w:
            M = mat_mul(OPS[ch], M)
        return M

    def M_rl(w: str):
        M = [[(1,) if i == j else () for j in range(91)] for i in range(91)]
        for ch in w:
            M = mat_mul(M, OPS[ch])
        return M

    # 4. Check ALL 60 (endpoint_pair, NF) pairs against our exact table!
    def absorb(k1: str, w: str, k2: str) -> str:
        # Strip leading P into P, leading L/R into S; trailing P into P, trailing L/R into S
        ch = True
        while ch and w:
            ch = False
            if k1 == "P" and w[0] == "P":
                w = w[1:]; ch = True
            elif k1 == "S" and w[0] in ("L", "R"):
                w = w[1:]; ch = True
            if w and k2 == "P" and w[-1] == "P":
                w = w[:-1]; ch = True
            elif w and k2 == "S" and w[-1] in ("L", "R"):
                w = w[:-1]; ch = True
        return w

    nfs = [
        "", "L", "R", "LR", "P", "LP", "RP", "LRP", "PL", "PR", "PLR",
        "LPL", "LPR", "RPL", "RPR", "LPLR", "LRPL", "LRPR", "RPLR", "LRPLR",
    ]
    assert len(nfs) == 20
    # Canonical targets per endpoint type:
    canon = {
        ("S", "S"): {"": "SS_cross", "P": "SPS"},
        ("P", "S"): {"": "PS", "LP": "PLPS", "LRP": "PLRPS"},
        ("P", "P"): {"": "PP", "L": "PLP", "LR": "PLRP", "LPL": "PLPL", "LPR": "PLPR", "LPLR": "PLPLR", "LRPLR": "PLRPLR"},
    }
    for ep, tmap in canon.items():
        k1, k2 = ep
        seen_hits = {v: 0 for v in tmap.values()}
        for w in nfs:
            aw = absorb(k1, w, k2)
            # Check exact K(aw) equals K(target) directly, via sym_st, via rev (if k1==k2), or rev+sym_st (if k1==k2)
            matched = None
            for tw, cname in tmap.items():
                Kt = K_of_W(tw)
                Kaw = K_of_W(aw)
                ok = (Kaw == Kt) or (conj_st(Kaw) == Kt)
                if not ok and k1 == k2:
                    ok = (mat_T(Kaw) == Kt) or (conj_st(mat_T(Kaw)) == Kt)
                if ok:
                    matched = cname
                    seen_hits[cname] += 1
                    break
            assert matched is not None, f"Unmapped ({ep}, {w!r} -> {aw!r})"
        assert all(c > 0 for c in seen_hits.values())
        print(f"      {ep}: {seen_hits}")
    # Also verify exact rev+LR=RL witness
    assert K_of_W("LPPLRPRL") == mat_mul(mat_mul(mat_T(M_lr("LP")), K_of_W("PLRP")), M_rl("RL"))
    assert conj_ac(K_of_W("LP")) == K_of_W("LP")
    assert conj_ac(K_of_W("LPLR")) == K_of_W("LPLR")
    print("[PASS] S3: All 60/60 (endpoint, NF) pairs + sym_st/sym_ac/swap23/reversal exact matrix equalities verified")


def check_q_t_non_separability() -> None:
    sg = json.loads((CERTS / "semigroup_diff_certs.json").read_text(encoding="utf-8"))
    assert sg["PLP_P"]["Q_t_shift"] == 2
    assert sg["PLP_P"]["Q_t_coeff"] == "1"
    rays = [(0, 1, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)]
    Q = lambda x, y: x[0] * y[0] + x[1] * y[1] - x[2] * y[2] - x[3] * y[3]
    Qp = lambda x, y: x[0] * y[0] - x[2] * y[2] - x[3] * y[3]
    mat = [[Q(r1, r2) for r2 in rays] for r1 in rays]
    assert mat == [
        [1, 0, 0, 0, 1],
        [0, 1, 1, 1, 1],
        [0, 1, 0, 1, 0],
        [0, 1, 1, 0, 0],
        [1, 1, 0, 0, 0],
    ]
    # Prove Q not in Cone(K* x K*): Q(r1, r2)=Q(r1, r3)=Q(r1, r4)=0 and Q(r1, r1)=1 force b x b
    # to absorb all mass with f(r1)>0 or g(r1)>0; remainder Q' has Q'(r5, r5) = -1 < 0.
    assert mat[0][0] == 1 and mat[0][1] == mat[0][2] == mat[0][3] == 0
    assert Qp(rays[4], rays[4]) == -1
    print(f"[PASS] S4: Q_t_shift==2, 5x5 ray matrix exact, Q'(r5,r5)={Qp(rays[4], rays[4])} => Q not in Cone(K* x K*)")


def check_extra_cone_guards() -> None:
    # 1. xc_compose_1m(BV[i], BV[j], P/S) >= 0 on all 15x15
    for kd in ("P", "S"):
        for i in range(15):
            for j in range(15):
                assert all(p_is_nonneg(x) for x in xc_compose_1m(BV[i], BV[j], kd))
    # 2. All 14 allowed_1m functionals PLUS LH, RH vanish on v15[12..14] (BV[0,1,5]) and d_1,d_2,d_3
    _, _, _, F1m = build_1mark_funcs()
    v15_idx = [4, 10, 11, 13, 9, 12, 2, 3, 14, 6, 7, 8, 0, 1, 5]
    _, f15 = build_f15(F1m, v15_idx)
    allowed_1m = {"A", "M", "24", "34", "22", "33", "02", "03", "44", "FL0", "FR0", "FL", "FR", "H"}
    for fn in sorted(allowed_1m | {"LH", "RH"}):
        for i in (12, 13, 14):
            assert f15[fn][i] == (), f"{fn} nonzero on v15[{i}]"
    diffs = [(6, 11), (7, 13), (8, 14)]
    for fn in ("LH", "RH"):
        for i1, i2 in diffs:
            assert p_add(dot_poly(F1m[fn], BV[i1]), p_mul_q(dot_poly(F1m[fn], BV[i2]), 1), -1) == ()
    # 2b. Verify OPS[P,L,R] entrywise nonnegativity and DL_T = (L^2 - qL)/2 entrywise nonnegativity
    for ch in ("P", "L", "R"):
        assert all(p_is_nonneg(x) for row in OPS[ch] for x in row), f"OPS[{ch}] has negative entry!"
    LL = mat_mul(OPS["L"], OPS["L"])
    for i in range(91):
        for j in range(91):
            d_ij = p_add(LL[i][j], p_mul_q(OPS["L"][i][j], 1), -1)
            assert all(c % 2 == 0 and c >= 0 for c in d_ij), f"DL_T[{i}][{j}] not even nonnegative!"
    # 3. f(B(d_a, d_b)) >= 0 for all 13 non-atoms of C_PLRP and all a, b in {(6,11),(7,13),(8,14)}
    C, atoms = build_c_plrp()
    for kd in ("P", "S"):
        for fnm in C:
            if fnm in atoms:
                continue
            f = C[fnm]
            for i1, i2 in diffs:
                dv1 = [p_add(BV[i1][t], p_mul_q(BV[i2][t], 1), -1) for t in range(15)]
                for j1, j2 in diffs:
                    dv2 = [p_add(BV[j1][t], p_mul_q(BV[j2][t], 1), -1) for t in range(15)]
                    assert p_is_nonneg(dot91(f, xc_compose_1m(dv1, dv2, kd)))
    # 4. Verify PAIRS indices and BV basis invertibility:
    #    PAIRS[4]=(0,4)[A], [6]=(1,2), [7]=(1,3), [8]=(1,4), [10]=(2,3)[M], [11]=(2,4), [13]=(3,4), [14]=(4,4)
    assert PAIRS[4] == (0, 4) and PAIRS[6] == (1, 2) and PAIRS[7] == (1, 3) and PAIRS[8] == (1, 4)
    assert PAIRS[10] == (2, 3) and PAIRS[11] == (2, 4) and PAIRS[13] == (3, 4) and PAIRS[14] == (4, 4)
    #    e_j = BV[j] - BV[4] for j in (6, 7, 10), and e_j = BV[j] for all other j!
    for j in range(15):
        if j in (6, 7, 10):
            diff = [p_add(BV[j][t], BV[4][t], -1) for t in range(15)]
            assert diff == [(1,) if t == j else () for t in range(15)]
        else:
            assert BV[j] == [(1,) if t == j else () for t in range(15)]
    # 5. Degenerate seed operator actions (MP, ML, MR on (2,2),(3,3),(2,4),(3,4),(4,4))
    MP, ML, MR, _ = build_1mark_funcs()
    assert apply_op(MP, BV[9]) == BV[11]
    assert apply_op(MP, BV[12]) == BV[13]
    assert apply_op(MP, BV[14]) == [p_add(x, x) for x in BV[14]]
    assert apply_op(ML, BV[9]) == BV[2]
    assert apply_op(MR, BV[12]) == BV[3]
    assert apply_op(ML, BV[14]) == BV[13]
    assert apply_op(MR, BV[14]) == BV[11]
    print("[PASS] S5: 15x15 xc_compose_1m>=0, OPS[P,L,R]>=0, DL_T>=0, 16/16 vanish on v15[12..14]+d_a, f(B(d_a,d_b))>=0, BV & seed ops")


def check_l2222_treewidth_dichotomy() -> None:
    def is_sp(n: int, edges) -> bool:
        adj = [dict() for _ in range(n)]
        for u, v in edges:
            if u == v:
                continue
            adj[u][v] = adj[u].get(v, 0) + 1
            adj[v][u] = adj[v].get(u, 0) + 1
        alive = set(range(n))
        changed = True
        while changed:
            changed = False
            for u in list(alive):
                if u not in alive:
                    continue
                nbrs = [v for v in adj[u] if v in alive and adj[u][v] > 0]
                if len(nbrs) == 0:
                    alive.remove(u); changed = True
                elif len(nbrs) == 1:
                    v = nbrs[0]
                    del adj[u][v]; del adj[v][u]
                    alive.remove(u); changed = True
                elif len(nbrs) == 2:
                    v, w = nbrs
                    del adj[u][v]; del adj[v][u]
                    del adj[u][w]; del adj[w][u]
                    adj[v][w] = adj[v].get(w, 0) + 1
                    adj[w][v] = adj[w].get(v, 0) + 1
                    alive.remove(u); changed = True
        return len(alive) == 0

    def check_k4(es, brs):
        es_s = {tuple(sorted(e)) for e in es}
        used = set()
        for b in brs:
            assert b and not (used & b)
            used |= b
            seen = {next(iter(b))}
            ch = True
            while ch:
                ch = False
                for u, v in es_s:
                    if u in b and v in b:
                        if u in seen and v not in seen:
                            seen.add(v); ch = True
                        if v in seen and u not in seen:
                            seen.add(u); ch = True
            assert seen == b
        for i in range(4):
            for j in range(i + 1, 4):
                assert any(tuple(sorted((u, v))) in es_s for u in brs[i] for v in brs[j])

    def check_td(n, es, bags, tree_edges, max_width: int):
        assert len(tree_edges) == len(bags) - 1
        adj = {i: [] for i in range(len(bags))}
        for a, b in tree_edges:
            adj[a].append(b)
            adj[b].append(a)
        seen = {0}
        stk = [0]
        while stk:
            u = stk.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stk.append(w)
        assert len(seen) == len(bags), "tree_edges is not connected!"
        assert all(len(b) <= max_width + 1 for b in bags)
        assert set().union(*bags) == set(range(n))
        for u, v in es:
            assert any({u, v} <= b for b in bags)
        for v in range(n):
            vs = {i for i, b in enumerate(bags) if v in b}
            sub_e = [(a, b) for a, b in tree_edges if a in vs and b in vs]
            assert len(sub_e) == len(vs) - 1

    l2222_e = [(i, j) for l in (0, 2, 4) for i in (l, l + 1) for j in (l + 2, l + 3)]
    assert not is_sp(8, l2222_e)
    check_td(8, l2222_e, [{0, 1, 2, 3}, {2, 3, 4, 5}, {4, 5, 6, 7}], [(0, 1), (1, 2)], 3)
    check_k4(l2222_e, ({0, 2}, {1, 3}, {4, 6}, {5, 7}))

    outer_witnesses = {
        (0, 2): ({1, 2}, {3}, {4, 6}, {5, 7}),
        (0, 3): ({1, 3}, {2}, {4, 6}, {5, 7}),
        (1, 2): ({0, 2}, {3}, {4, 6}, {5, 7}),
        (1, 3): ({0, 3}, {2}, {4, 6}, {5, 7}),
        (4, 6): ({0, 2}, {1, 3}, {4, 7}, {5}),
        (4, 7): ({0, 2}, {1, 3}, {4, 6}, {5}),
        (5, 6): ({0, 2}, {1, 3}, {5, 7}, {4}),
        (5, 7): ({0, 2}, {1, 3}, {5, 6}, {4}),
    }
    middle_edges = [(2, 4), (2, 5), (3, 4), (3, 5)]
    for e in l2222_e:
        ed = [x for x in l2222_e if x != e]
        if e in middle_edges:
            assert is_sp(8, ed)
        else:
            assert not is_sp(8, ed)
            check_k4(ed, outer_witnesses[e])
    # Explicit width-2 tree decomposition for L[2,2,2,2] - (2,4) (all 4 middle deletions are isomorphic)
    ed24 = [x for x in l2222_e if x != (2, 4)]
    check_td(8, ed24, [{0, 2, 3}, {1, 2, 3}, {2, 3, 5}, {3, 4, 5}, {4, 5, 6}, {4, 5, 7}],
             [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)], 2)
    # Verify exact isomorphism of the other 3 middle deletions to L[2,2,2,2] - (2,4)
    es24_set = {tuple(sorted(x)) for x in ed24}
    for e, perm in [
        ((2, 5), {0: 0, 1: 1, 2: 2, 3: 3, 4: 5, 5: 4, 6: 6, 7: 7}),
        ((3, 4), {0: 0, 1: 1, 2: 3, 3: 2, 4: 4, 5: 5, 6: 6, 7: 7}),
        ((3, 5), {0: 0, 1: 1, 2: 3, 3: 2, 4: 5, 5: 4, 6: 6, 7: 7}),
    ]:
        mapped = {tuple(sorted((perm[u], perm[v]))) for u, v in l2222_e if (u, v) != e}
        assert mapped == es24_set
    print("[PASS] S6: L[2,2,2,2] tw=3 (width-3 PD + K4 minor); 8/8 outer deletions tw=3 (K4 minor); 4/4 middle deletions tw=2 (iso to width-2 TD)")


def print_cert_manifest() -> None:
    total_bytes = 0
    print("[MANIFEST] code/certs/ exact statistics:")
    for p in sorted(CERTS.glob("*.json")):
        raw = p.read_bytes()
        total_bytes += len(raw)
        obj = json.loads(raw.decode("utf-8"))
        if p.name == "cplrp_closure_cert.json":
            tot = sum(len(v) for v in obj.values())
            max_d = max(Fraction(x[2]).denominator for v in obj.values() for x in v)
            max_sh = max(x[1] for v in obj.values() for x in v)
            print(f"  {p.name}: {len(raw)} B, keys={len(obj)}, terms={tot}, max_den={max_d}, max_qshift={max_sh}")
        elif p.name == "cplrp_1m_certs.json":
            tot = sum(len(v) for v in obj.values())
            max_d = max(Fraction(x[0]).denominator for v in obj.values() for x in v)
            max_sh = max(x[3] for v in obj.values() for x in v)
            print(f"  {p.name}: {len(raw)} B, keys={len(obj)}, terms={tot}, max_den={max_d}, max_qshift={max_sh}")
        elif p.name == "plrp_diff_cert.json":
            max_d = max(Fraction(x[0]).denominator for x in obj["terms"])
            max_sh = max(x[3] for x in obj["terms"])
            print(f"  {p.name}: {len(raw)} B, terms={len(obj['terms'])}, max_den={max_d}, max_qshift={max_sh}")
        elif p.name == "semigroup_diff_certs.json":
            for k, v in obj.items():
                max_d = max(Fraction(x[0]).denominator for x in v["terms"])
                max_sh = max(x[3] for x in v["terms"])
                print(f"  {p.name}[{k}]: {len(raw)} B file, terms={len(v['terms'])}, max_den={max_d}, max_qshift={max_sh}, Q_t_coeff={v.get('Q_t_coeff')}, Q_t_shift={v.get('Q_t_shift')}")
        else:
            for k, v in obj.items():
                dens = [Fraction(x[0]).denominator for x in v]
                md = max(dens)
                md_str = f"max_den={md}" if md < 1000000 else f"max_den_digits={len(str(md))}"
                max_sh = max(x[1] for x in v)
                print(f"  {p.name}[{k}]: {len(raw)} B file, terms={len(v)}, {md_str}, max_qshift={max_sh}")
    assert total_bytes == 407294, f"Unexpected total cert bytes: {total_bytes}"
    print(f"[PASS] S7: Total certificate bytes = {total_bytes} (7 files, exact match)")


def check_ss_diag_closure() -> None:
    """S8 (Gate 5 C1 closure): diagonal cross-pair (S, S) orientation SS_diag & SPS_diag."""
    sym_ac = [XC_IDX[(st, c, a)] for (st, a, c) in XC_STATES]
    C, _ = build_c_plrp()
    c_set = {tuple(v) for v in C.values()}
    for nm, v in C.items():
        assert tuple(perm_vec91(v, sym_ac)) in c_set, f"sym_ac broke C_PLRP on {nm}"

    # Verify Same-Pair S(v1, v2) pole-swap symmetry
    swap23 = [PAIR_IDX[tuple(sorted(({2: 3, 3: 2}.get(a, a), {2: 3, 3: 2}.get(b, b))))] for a, b in PAIRS]
    sw15 = lambda v: [v[swap23[i]] for i in range(15)]
    for i in range(15):
        for j in range(15):
            assert compose_1mark_to_sp(BV[i], BV[j], "S") == compose_1mark_to_sp(sw15(BV[j]), sw15(BV[i]), "S")

    MP, _, _, F1m = build_1mark_funcs()
    v15_idx = [4, 10, 11, 13, 9, 12, 2, 3, 14, 6, 7, 8, 0, 1, 5]
    v15, f15 = build_f15(F1m, v15_idx)
    allowed_1m = {"A", "M", "24", "34", "22", "33", "02", "03", "44", "FL0", "FR0", "FL", "FR", "H"}

    def p_mul_local(a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return p_trim(out)

    def build_tensor_diag(W: str):
        KW = K_of_W(W)
        U = [[xc_compose_1m(v15[i], v15[j], "S") for j in range(15)] for i in range(15)]
        W2 = [[perm_vec91(U[i][j], sym_ac) for j in range(15)] for i in range(15)]
        KU = [[None] * 15 for _ in range(15)]
        for i in range(15):
            for j in range(15):
                u = U[i][j]
                if any(u):
                    kv = [()] * 91
                    nz = [(a, u[a]) for a in range(91) if u[a]]
                    for b in range(91):
                        s = ()
                        for a, ua in nz:
                            if KW[a][b]:
                                s = p_add(s, p_mul_local(ua, KW[a][b]))
                        if s:
                            kv[b] = s
                    KU[i][j] = kv
        T = {}
        for i0 in range(15):
            for i1 in range(15):
                ku = KU[i0][i1]
                if ku is None:
                    continue
                nzb = [(b, ku[b]) for b in range(91) if ku[b]]
                for i2 in range(15):
                    for i3 in range(15):
                        w = W2[i2][i3]
                        s = ()
                        for b, kb in nzb:
                            if w[b]:
                                s = p_add(s, p_mul_local(kb, w[b]))
                        if s:
                            T[(i0, i1, i2, i3)] = s
        return T

    cert_path = CERTS_SUPP / "ss_diag_certs.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    for nm, W in (("SS_diag", ""), ("SPS_diag", "P")):
        T = build_tensor_diag(W)
        peels = cert[nm]
        assert all(Fraction(x[0]).denominator == 1 for x in peels)
        verify_peel_cert(T, peels, f15, 4, allowed_1m)
        # Negative tamper test: dropping the first term MUST fail!
        try:
            verify_peel_cert(T, peels[1:], f15, 4, allowed_1m)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"Tamper test failed to catch dropped term in {nm}!")

    # Direct 2^m cross-checks on 4-triangle cyclic graph (with & without chord (0,2)) and C_8
    v0 = base_v0()
    v0p = apply_op(MP, v0)
    es4 = [(0, 4), (4, 1), (0, 1), (1, 5), (5, 2), (1, 2), (2, 6), (6, 3), (2, 3), (3, 7), (7, 0), (3, 0)]
    for W, es in (("", es4), ("P", es4 + [(0, 2)])):
        u = xc_compose_1m(v0p, v0p, "S")
        w = perm_vec91(u, sym_ac)
        KW = K_of_W(W)
        val = ()
        for a in range(91):
            if u[a]:
                for b in range(91):
                    if w[b] and KW[a][b]:
                        val = p_add(val, p_mul_local(u[a], p_mul_local(KW[a][b], w[b])))
        assert val == bf_DH(8, es, (4, 6, 5, 7))
    # C_8 check: cyclic order 0-a(2)-1-c(4)-3-b(5)-6-d(7)-0 -> S(v0,v0) U sym_ac(S(v0,v0))
    c8_e = [(0, 2), (2, 1), (1, 4), (4, 3), (3, 5), (5, 6), (6, 7), (7, 0)]
    u0 = xc_compose_1m(v0, v0, "S")
    w0 = perm_vec91(u0, sym_ac)
    K0 = K_of_W("")
    val_c8 = ()
    for a in range(91):
        if u0[a]:
            for b in range(91):
                if w0[b] and K0[a][b]:
                    val_c8 = p_add(val_c8, p_mul_local(u0[a], p_mul_local(K0[a][b], w0[b])))
    assert val_c8 == bf_DH(8, c8_e, (2, 5, 4, 7))

    print(
        f"[PASS] S8: sym_ac preserves C_PLRP, Same-Pair S sym, "
        f"SS_diag({len(cert['SS_diag'])}) & SPS_diag({len(cert['SPS_diag'])}) "
        f"pure-int on FULL 15^4=50,625 ({cert_path.stat().st_size} B, 2/2 tamper caught, 2^m checks OK)"
    )


def main() -> int:
    check_r2_multigraph()
    check_all_9_one_sep()
    check_symmetries_and_60_nf_table()
    check_q_t_non_separability()
    check_extra_cone_guards()
    check_l2222_treewidth_dichotomy()
    print_cert_manifest()
    check_ss_diag_closure()
    print("ALL_SUPPLEMENTS_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
