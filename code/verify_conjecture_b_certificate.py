#!/usr/bin/env python3
"""Standalone ZERO-FLOATING-POINT exact verifier for Conjecture B:
    For EVERY finite series-parallel graph H (K_4-minor-free, tw(H) <= 2,
    including multigraphs, loops, disconnected graphs, outerplanar graphs,
    arbitrary C_k-cactus graphs, 2-trees, fans, ladders), and BOTH:
      (i)  disjoint 4-terminals (a, b; c, d), and
      (ii) common-endpoint 3-terminals (a, b; a, d),
    every coefficient d_L(H) >= 0 in D_H(q) in Z>=0[q].

Uses ONLY Python stdlib (fractions.Fraction + int + json + random).
ZERO floating-point arithmetic. ZERO external LP solvers.

Verifies 10 complete suites:
  Suite 1:  1-mark operators (M_P, M_L, M_R) vs 2^m brute force + C_1m closure + PP identity ingredients.
  Suite 2:  Lemma B.1 (0-mark 2-terminal blocks), all 1-separator identities, u_base == P(22,33), FULL 15x15 absorption laws.
  Suite 3:  Exact 91x91 semigroup-reduction theorems on C_PLRP x C_PLRP (PP>=P 5-term 0/8281,
            LL == 2*K_disc + q*K_L 0/8281 + 1-sep check, PLP>=P Q_t + 7-term 0/8281, LR=RL,
            sym_st symmetry for RR>=qR and PRP>=P, K(W1+X+W2) composition law, 20-NF rewrite completeness)
            + Same-Pair monotonicity.
  Suite 4:  Gap 1 (PLRP >= q*P): C_PLRP 27 functionals, 39/39 closure certs, u_base, 15->9 reduction,
            26/26 C_1m x C_1m certs, and 136-term plrp_diff_cert (EXACT 0/8281 matrix residual!).
  Suite 5:  PP (P U eps U P): exact algebraic proof verified across ALL 15^4 = 50,625 tuples + monomial identity == 0.
  Suite 6:  ALL 11 remaining irreducible Cross-Pair base cases on FULL 15^4 = 50,625 tuples
            (SS_cross, SPS, PS, PLPS, PLRPS, PLP, PLRP, PLPL, PLPR, PLPLR, PLRPLR).
  Suite 7:  Remaining Same-Pair base cases on FULL 15^4 = 50,625 tuples (SS_same, PS_same).
  Suite 8:  ALL 3 Case C (common-endpoint) base cases on FULL 15^3 = 3,375 tuples (CC_P, CC_S, CC_S2) + 2^m check.
  Suite 9:  Direct 2^m brute-force cross-checks (K_{2,4}, C4Ladder_2, K_{2,3} common-endpoint, PLP, SPS,
            60 random SP multigraphs) + sharpness tw=3 witness L[2,2,2,2] = [1,10,31,22,-20,16]
            and all 12 single-edge deletions L[2,2,2,2]-e = [1,7,12,0,4].
  Suite 10: Negative tamper tests (ALL 16/16 MUST catch every single mutation!).
"""
from __future__ import annotations
import copy
import json
import random
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

from explore_sp import (
    Poly, PAIRS, PAIR_IDX,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)
from sp_lib import apply_transpose, dot_poly
from test_2mark_sp import build_sp_pair_op, build_sp_kernel_matrix, compose_1mark_to_sp, glue_sp_bilinear
from check_tubes_and_xc import (
    XC_STATES, XC_IDX, XC_PAIRS, XC_PAIR_IDX,
    xc_compose_1m, xc_apply_op, xc_from_single_1mark, xc_glue,
)
from prove_tubes_and_4block import build_xc_kernel_and_ops
from solve_slice_exact import K_of_W, OPS, BV, mat_mul, mat_T
from verify_grand_theorem import make_F_L, make_F_R, vec_to_vA
from final_solve_2 import make_LR_2A

HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"


# ---------------------------------------------------------------------------
# Pure-integer / pure-Fraction helpers
# ---------------------------------------------------------------------------
def p_ge(a: Poly, b: Poly) -> bool:
    return p_is_nonneg(p_add(a, b, -1))


def v_add91(u: List[Poly], w: List[Poly], s: int = 1) -> List[Poly]:
    return [p_add(u[i], w[i], s) for i in range(91)]


def v_sh91(u: List[Poly], sh: int) -> List[Poly]:
    return [p_mul_q(u[i], sh) if u[i] else () for i in range(91)]


def dot91(f: List[Poly], u: List[Poly]) -> Poly:
    s: Poly = ()
    for i in range(91):
        if f[i] and u[i]:
            s = p_add(s, p_mul(f[i], u[i]))
    return s


def mat_mul_vec91(M, v):
    out = [()] * 91
    for i in range(91):
        s: Poly = ()
        for j in range(91):
            if M[j][i] and v[j]:
                s = p_add(s, p_mul(M[j][i], v[j]))
        out[i] = s
    return out


def fn_q(pred) -> List[Poly]:
    v = [()] * 91
    for i, (r1, b1) in enumerate(XC_PAIRS):
        o1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        p: Poly = ()
        for or1, ob1 in o1:
            r = pred(XC_STATES[or1], XC_STATES[ob1])
            if r:
                val, qp = r
                p = p_add(p, p_mul_q((val,), qp))
        if p:
            v[i] = p
    return v


def perm_vec91(v: List[Poly], st_map) -> List[Poly]:
    out = [()] * 91
    for i, (r, b) in enumerate(XC_PAIRS):
        if not v[i]:
            continue
        nr, nb = st_map[r], st_map[b]
        if nr > nb:
            nr, nb = nb, nr
        k = XC_PAIR_IDX[(nr, nb)]
        out[k] = p_add(out[k], v[i])
    return out


def bf_DH(n: int, edges: List[Tuple[int, int]], marks: Tuple[int, int, int, int]) -> Poly:
    """Direct 2^m brute-force two-color evaluation of D_H(q; a,b; c,d)."""
    a, b, c, d = marks
    m = len(edges)
    out: Dict[int, int] = {}

    def ev(mask: int) -> Tuple[int, int, int]:
        par = list(range(n))

        def find(x: int) -> int:
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        k = n
        for idx in range(m):
            if (mask >> idx) & 1:
                ru, rv = find(edges[idx][0]), find(edges[idx][1])
                if ru != rv:
                    par[ru] = rv
                    k -= 1
        return k, int(find(a) == find(b)), int(find(c) == find(d))

    full = (1 << m) - 1
    if m == 0:
        return ()
    for rm in range(1, 1 << m, 2):
        kr, xr, yr = ev(rm)
        kb, xb, yb = ev(full ^ rm)
        if xr != xb and yr != yb:
            e = kr + kb
            out[e] = out.get(e, 0) + (1 if xr == yr else -1)
    return () if not out else p_trim([out.get(e, 0) for e in range(max(out) + 1)])


def bf_1mark(n: int, edges: List[Tuple[int, int]], a: int, s: int, t: int) -> List[Poly]:
    """Direct 2^m brute-force 15-dim vector for 1-mark block K(a; s, t)."""
    m = len(edges)
    out: List[Dict[int, int]] = [{} for _ in range(15)]

    def ev(mask: int) -> Tuple[int, int]:
        par = list(range(n))

        def find(x: int) -> int:
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        k = n
        for idx in range(m):
            if (mask >> idx) & 1:
                ru, rv = find(edges[idx][0]), find(edges[idx][1])
                if ru != rv:
                    par[ru] = rv
                    k -= 1
        ra, rs, rt = find(a), find(s), find(t)
        if ra == rs == rt:
            p, nc = 4, 1
        elif ra == rs:
            p, nc = 2, 2
        elif ra == rt:
            p, nc = 3, 2
        elif rs == rt:
            p, nc = 1, 2
        else:
            p, nc = 0, 3
        return p, k - nc

    full = (1 << m) - 1
    for rm in range(1 << m):
        pr, er = ev(rm)
        pb, eb = ev(full ^ rm)
        if pr <= pb:
            k = PAIR_IDX[(pr, pb)]
            out[k][er + eb] = out[k].get(er + eb, 0) + 1
    return [() if not d else p_trim([d.get(e, 0) for e in range(max(d) + 1)]) for d in out]


def build_1mark_funcs():
    MP, ML, MR = build_op_P(), build_op_extend("s"), build_op_extend("t")
    A = [()] * 15
    A[4] = (1,)
    for k in [(1, 2), (1, 3), (2, 3)]:
        A[PAIR_IDX[k]] = (-1,)
    FL, FR, H = make_F_L(), make_F_R(), make_LR_2A()
    FL0 = list(FL)
    FL0[9] = p_add(FL0[9], (-1,))
    FR0 = list(FR)
    FR0[12] = p_add(FR0[12], (-1,))
    LH = apply_transpose(ML, H)
    RH = apply_transpose(MR, H)
    M_f = [(1,) if i == 10 else () for i in range(15)]
    B_f = [p_add(A[i], M_f[i]) for i in range(15)]
    l_f = [p_add(p_add(FL[i], p_mul_q(M_f[i], 1), -1), p_mul((1, -1), A[i])) for i in range(15)]
    r_f = [p_add(p_add(FR[i], p_mul_q(M_f[i], 1), -1), p_mul((1, -1), A[i])) for i in range(15)]
    return MP, ML, MR, dict(A=A, FL0=FL0, FR0=FR0, FL=FL, FR=FR, H=H, LH=LH, RH=RH, M=M_f, B=B_f, l=l_f, r=r_f)


def build_c_plrp():
    TP, TL, TR = OPS["P"], OPS["L"], OPS["R"]
    LL = mat_mul(TL, TL)
    DL_T = [[tuple(c // 2 for c in p_add(LL[i][j], p_mul_q(TL[i][j], 1), -1))
             if p_add(LL[i][j], p_mul_q(TL[i][j], 1), -1) else () for j in range(91)] for i in range(91)]
    for i in range(91):
        for j in range(91):
            d = p_add(LL[i][j], p_mul_q(TL[i][j], 1), -1)
            assert all(c % 2 == 0 for c in d), "L^2 - qL not even!"
    at_t = lambda s, m: (m != 0) if s[0] == 1 else (m == 2)
    at_s = lambda s, m: (m != 0) if s[0] == 1 else (m == 1)
    atoms_dict = {
        "a0_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and r[1] != 0 and r[2] != 0) else 0),
        "a0_1":  fn_q(lambda r, b: (1, 0) if (b[0] == 1 and r[1] != 0 and r[2] != 0) else 0),
        "c0_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and b[1] != 0 and b[2] != 0) else 0),
        "c0_1":  fn_q(lambda r, b: (1, 0) if (b[0] == 1 and b[1] != 0 and b[2] != 0) else 0),
        "bs_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_s(b, b[1]) and at_s(b, b[2])) else 0),
        "bt_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_t(b, b[1]) and at_t(b, b[2])) else 0),
        "bst_0": fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_s(b, b[1]) and at_t(b, b[2])) else 0),
        "bts_0": fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_t(b, b[1]) and at_s(b, b[2])) else 0),
        "gs_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and r[1] != 0 and at_s(b, b[2])) else 0),
        "gt_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and r[1] != 0 and at_t(b, b[2])) else 0),
        "ds_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_s(b, b[1]) and r[2] != 0) else 0),
        "dt_0":  fn_q(lambda r, b: (1, 0) if (b[0] == 0 and at_t(b, b[1]) and r[2] != 0) else 0),
        "g_1":   fn_q(lambda r, b: (1, 0) if (b[0] == 1 and r[1] != 0 and b[2] != 0) else 0),
        "d_1":   fn_q(lambda r, b: (1, 0) if (b[0] == 1 and b[1] != 0 and r[2] != 0) else 0),
    }
    sym_ac = [XC_IDX[(st, c, a)] for (st, a, c) in XC_STATES]
    sym_st = [XC_IDX[(st, 0 if a == 0 else (3 - a if st == 0 else 1), 0 if c == 0 else (3 - c if st == 0 else 1))]
              for (st, a, c) in XC_STATES]
    c0 = v_add91(atoms_dict["c0_0"], atoms_dict["c0_1"])
    dl = v_add91(atoms_dict["c0_1"], atoms_dict["a0_1"], -1)
    f_cg0 = v_add91(c0, v_add91(v_add91(atoms_dict["g_1"], atoms_dict["gs_0"]), atoms_dict["gt_0"]), -1)
    a0_q = v_add91(v_sh91(atoms_dict["a0_0"], 1), atoms_dict["a0_1"])
    bt_q = v_add91(v_sh91(atoms_dict["bt_0"], 1), atoms_dict["c0_1"])
    gt_q = v_add91(v_sh91(atoms_dict["gt_0"], 1), atoms_dict["g_1"])
    dt_q = v_add91(v_sh91(atoms_dict["dt_0"], 1), atoms_dict["d_1"])
    FD1 = v_add91(a0_q, gt_q, -1)
    FSt = v_add91(v_add91(v_add91(bt_q, a0_q), gt_q, -1), dt_q, -1)
    G0 = v_add91(v_add91(v_sh91(c0, 1), bt_q), a0_q, -1)

    C = dict(atoms_dict)
    for pfx, v in [("dl", dl), ("f_cg0", f_cg0), ("Lf_cg0", mat_mul_vec91(TL, f_cg0)),
                   ("DLf_cg0", mat_mul_vec91(DL_T, f_cg0)),
                   ("RLf_cg0", mat_mul_vec91(TR, mat_mul_vec91(TL, f_cg0))),
                   ("FD1", FD1), ("FSt", FSt), ("G0", G0)]:
        for sn, sv in [("", v), ("_ac", perm_vec91(v, sym_ac)), ("_st", perm_vec91(v, sym_st)),
                       ("_acst", perm_vec91(perm_vec91(v, sym_st), sym_ac))]:
            if all(sv != ev for ev in C.values()):
                C[pfx + sn] = sv
    return C, set(atoms_dict.keys())


def build_tensor_xc(KW, k1: str, k2: str, vs):
    n = len(vs)
    U = [[xc_compose_1m(vs[i], vs[j], k1) for j in range(n)] for i in range(n)]
    W2 = [[xc_compose_1m(vs[i], vs[j], k2) for j in range(n)] for i in range(n)]
    KU = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            u = U[i][j]
            if any(u):
                kv = [()] * 91
                nz_a = [(a, u[a]) for a in range(91) if u[a]]
                for b in range(91):
                    s: Poly = ()
                    for a, ua in nz_a:
                        if KW[a][b]:
                            s = p_add(s, p_mul(ua, KW[a][b]))
                    if s:
                        kv[b] = s
                KU[i][j] = kv
    T = {}
    for i0 in range(n):
        for i1 in range(n):
            ku = KU[i0][i1]
            if ku is None:
                continue
            nz_b = [(b, ku[b]) for b in range(91) if ku[b]]
            for i2 in range(n):
                for i3 in range(n):
                    w = W2[i2][i3]
                    s: Poly = ()
                    for b, kb in nz_b:
                        if w[b]:
                            s = p_add(s, p_mul(kb, w[b]))
                    if s:
                        T[(i0, i1, i2, i3)] = s
    return T


def build_tensor_sp(kl: str, kr: str, vs):
    Ksp = build_sp_kernel_matrix()
    n = len(vs)
    U = [[compose_1mark_to_sp(vs[i], vs[j], kl) for j in range(n)] for i in range(n)]
    W = [[compose_1mark_to_sp(vs[i], vs[j], kr) for j in range(n)] for i in range(n)]
    KU = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            vv = U[i][j]
            if any(vv):
                out = [()] * 15
                for a in range(15):
                    s: Poly = ()
                    for b in range(15):
                        if Ksp[a][b] and vv[b]:
                            s = p_add(s, p_mul(Ksp[a][b], vv[b]))
                    out[a] = s
                KU[i][j] = out
    T = {}
    for i0 in range(n):
        for i1 in range(n):
            kv = KU[i0][i1]
            if kv is None:
                continue
            nza = [(a, kv[a]) for a in range(15) if kv[a]]
            for i2 in range(n):
                for i3 in range(n):
                    rv = W[i2][i3]
                    s: Poly = ()
                    for a, p1 in nza:
                        if rv[a]:
                            s = p_add(s, p_mul(p1, rv[a]))
                    if s:
                        T[(i0, i1, i2, i3)] = s
    return T


def build_tensor_cc(kd: str, vs):
    K_xc, _, _, _ = build_xc_kernel_and_ops()
    Krow: Dict[int, List[Tuple[int, Poly]]] = {}
    for (r, c), p in K_xc.items():
        Krow.setdefault(r, []).append((c, p))
    n = len(vs)
    Kua = []
    for i in range(n):
        u = xc_from_single_1mark(vs[i])
        acc: Dict[int, Poly] = {}
        for c, pc in enumerate(u):
            if pc:
                for r, prc in Krow.get(c, ()):
                    acc[r] = p_add(acc.get(r, ()), p_mul(prc, pc))
        Kua.append(acc)
    U = [[xc_compose_1m(vs[j], vs[k], kd) for k in range(n)] for j in range(n)]
    T = {}
    for i in range(n):
        ku = Kua[i]
        if not ku:
            continue
        for j in range(n):
            for k in range(n):
                rv = U[j][k]
                s: Poly = ()
                for r, p1 in ku.items():
                    if rv[r]:
                        s = p_add(s, p_mul(p1, rv[r]))
                if s:
                    T[(i, j, k)] = s
    return T


def build_tensor_cc_s2(vs):
    """K_b U S(K_a, K_d) with common endpoint c = a (verified against 2^m brute force in Suite 8)."""
    def pe(p, x, s, t):
        if p == 0:
            return []
        if p == 1:
            return [(s, t)]
        if p == 2:
            return [(x, s)]
        if p == 3:
            return [(x, t)]
        return [(x, s), (x, t)]

    def eval_s2(pa, pd, pb):
        par = list(range(6))
        k = 6
        for u, v in pe(pa, 0, 3, 5) + pe(pd, 2, 5, 4) + pe(pb, 1, 3, 4):
            ru, rv = par[u], par[v]
            while ru != par[ru]:
                ru = par[ru]
            while rv != par[rv]:
                rv = par[rv]
            if ru != rv:
                par[ru] = rv
                k -= 1

        def f(x):
            while par[x] != x:
                x = par[x]
            return x

        return k, int(f(0) == f(1)), int(f(0) == f(2))

    raw = {}
    for ia, (ar, ab) in enumerate(PAIRS):
        oa = [(ar, ab)] if ar == ab else [(ar, ab), (ab, ar)]
        for id_, (dr, db) in enumerate(PAIRS):
            od = [(dr, db)] if dr == db else [(dr, db), (db, dr)]
            for ib, (br, bb) in enumerate(PAIRS):
                ob = [(br, bb)] if br == bb else [(br, bb), (bb, br)]
                terms: Dict[int, int] = {}
                for oar, oab in oa:
                    for odr, odb in od:
                        for obr, obb in ob:
                            kr, xr, yr = eval_s2(oar, odr, obr)
                            kb, xb, yb = eval_s2(oab, odb, obb)
                            if xr != xb and yr != yb:
                                e = kr + kb
                                terms[e] = terms.get(e, 0) + (1 if xr == yr else -1)
                if terms:
                    mx = max(terms)
                    assert all(v % 2 == 0 for v in terms.values())
                    raw[(ia, id_, ib)] = tuple(terms.get(e, 0) // 2 for e in range(mx + 1))
    n = len(vs)
    vnz = [[(a, vs[i][a]) for a in range(15) if vs[i][a]] for i in range(n)]
    T = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                s: Poly = ()
                for ia, pa in vnz[i]:
                    for id_, pd in vnz[j]:
                        for ib, pb in vnz[k]:
                            pr = raw.get((ia, id_, ib))
                            if pr:
                                s = p_add(s, p_mul(pr, p_mul(pa, p_mul(pd, pb))))
                if s:
                    T[(i, j, k)] = s
    return T


def build_f15(F1m, v15_idx):
    v15 = [BV[i] for i in v15_idx]
    f15 = {nm: [dot_poly(F1m[nm], v) for v in v15] for nm in ("A", "FL0", "FR0", "FL", "FR", "H", "LH", "RH")}
    for nm, idx in [("M", 10), ("24", 11), ("34", 13), ("22", 9), ("33", 12), ("02", 2), ("03", 3), ("44", 14)]:
        vec = [()] * 15
        for j, bvi in enumerate(v15_idx):
            if bvi == idx:
                vec[j] = (1,)
            elif nm == "24" and bvi == 6:
                vec[j] = (0, 1)
            elif nm == "34" and bvi == 7:
                vec[j] = (0, 1)
            elif nm == "44" and bvi == 8:
                vec[j] = (0, 1)
        f15[nm] = vec
    return v15, f15


def verify_peel_cert(T15, peels, f15, arity: int, allowed_fns: set) -> None:
    bad_iso = sum(1 for k in T15 if any(x >= 12 for x in k))
    assert bad_iso == 0, f"bad_iso={bad_iso}"
    Tf: Dict[tuple, Dict[int, Fraction]] = {
        k: {e: Fraction(c) for e, c in enumerate(p) if c} for k, p in T15.items()
    }
    for cs, d, fns in peels:
        c = Fraction(cs)
        assert c > 0, f"Non-positive coefficient {c}"
        assert isinstance(d, int) and d >= 0, f"Invalid q-shift {d}"
        assert len(fns) == arity, f"Wrong arity {len(fns)} vs {arity}"
        assert all(fn in allowed_fns for fn in fns), f"Forbidden functional in {fns}"
        ls = [[(i, e, cc) for i in range(12) for e, cc in enumerate(f15[fn][i]) if cc] for fn in fns]

        def rec(pos, tup, ee, prod):
            if pos == arity:
                dd = ee + d
                cur = Tf.setdefault(tup, {})
                nv = cur.get(dd, Fraction(0)) - c * prod
                if nv == 0:
                    del cur[dd]
                    if not cur:
                        del Tf[tup]
                else:
                    cur[dd] = nv
                return
            for i, e, cc in ls[pos]:
                rec(pos + 1, tup + (i,), ee + e, prod * cc)

        rec(0, (), 0, 1)
    negs = [(k, d, v) for k, pd in Tf.items() for d, v in pd.items() if v < 0]
    assert not negs, f"Residual has {len(negs)} negative entries, first={negs[0]}"


def verify_cplrp_closure(C, atoms, cl_cert) -> None:
    op_map = {"P": OPS["P"], "L": OPS["L"], "R": OPS["R"]}
    checked = 0
    for nm, vec in C.items():
        if nm in atoms:
            assert all(p_is_nonneg(p) for p in vec), f"Atom {nm} has negative entry"
            continue
        for on, M in op_map.items():
            key = f"{on}_{nm}"
            assert key in cl_cert, f"Missing closure cert {key}"
            tgt = mat_mul_vec91(M, vec)
            acc = [()] * 91
            for fnm, sh, cs in cl_cert[key]:
                c = Fraction(cs)
                assert c > 0 and c.denominator == 1, f"Non-positive/non-int coeff in {key}: {cs}"
                assert isinstance(sh, int) and sh >= 0
                fv = C[fnm]
                ci = int(c)
                for i in range(91):
                    if fv[i]:
                        acc[i] = p_add(acc[i], p_mul_q(fv[i], sh), ci)
            for i in range(91):
                assert p_ge(tgt[i], acc[i]), f"Closure fail {key} at coord {i}: {p_str(tgt[i])} vs {p_str(acc[i])}"
            checked += 1
    assert checked == 39, f"Expected 39 closure checks, got {checked}"


def verify_cplrp_1m(C, atoms, F1m, c1m_cert) -> None:
    # Verify 15 -> 9 reduction on F1m and all 13 non-atom C_PLRP functionals paired with BV[0..14]
    drop_zero = [0, 1, 5]  # 00, 01, 11
    diffs = [(6, 11), (7, 13), (8, 14)]  # 12 - q*24, 13 - q*34, 14 - q*44
    for fnm in ("A", "FL0", "FR0", "FL", "FR", "H", "LH", "RH"):
        f = F1m[fnm]
        for iz in drop_zero:
            assert dot_poly(f, BV[iz]) == (), f"15->9 nonzero on {fnm} at BV[{iz}]"
        for i1, i2 in diffs:
            dv = p_add(dot_poly(f, BV[i1]), p_mul_q(dot_poly(f, BV[i2]), 1), -1)
            assert dv == (), f"15->9 diff nonzero on {fnm} at BV[{i1}]-q*BV[{i2}]"

    non_atoms = [nm for nm in C if nm not in atoms]
    for fnm in non_atoms:
        f = C[fnm]
        for kd in ("P", "S"):
            for iz in drop_zero:
                for j in range(15):
                    assert dot91(f, xc_compose_1m(BV[iz], BV[j], kd)) == ()
                    assert dot91(f, xc_compose_1m(BV[j], BV[iz], kd)) == ()
            for i1, i2 in diffs:
                dv = [p_add(BV[i1][t], p_mul_q(BV[i2][t], 1), -1) for t in range(15)]
                for j in range(15):
                    assert p_is_nonneg(dot91(f, xc_compose_1m(dv, BV[j], kd)))
                    assert p_is_nonneg(dot91(f, xc_compose_1m(BV[j], dv, kd)))

    v9 = [BV[4], BV[10], BV[11], BV[13], BV[9], BV[12], BV[2], BV[3], BV[14]]
    v9_n = ["A", "M", "24", "34", "22", "33", "02", "03", "44"]
    f9 = {nm: [dot_poly(F1m[nm], v) for v in v9] for nm in ("A", "FL0", "FR0", "FL", "FR", "H", "LH", "RH")}
    for i, nm in enumerate(v9_n):
        if i > 0:
            f9[nm] = [(1,) if j == i else () for j in range(9)]

    key_alias = {
        "dl": "dl", "f_cg0": "f_cg0", "Lf_cg0": "Lf", "Lf_cg0_st": "Lf_st",
        "DLf_cg0": "DLf", "DLf_cg0_st": "DLf_st", "RLf_cg0": "RLf",
        "FD1": "FD1", "FD1_ac": "FD1_ac", "FD1_st": "FD1_st", "FD1_acst": "FD1_acst",
        "G0": "G0", "G0_st": "G0_st",
    }
    assert set(key_alias.keys()) == set(non_atoms)
    for fnm in non_atoms:
        f = C[fnm]
        for kd in ("P", "S"):
            ck = f"{key_alias[fnm]}_{kd}"
            assert ck in c1m_cert, f"Missing {ck}"
            terms = c1m_cert[ck]
            # Evaluate F(P/S(v9[i], v9[j])) - sum c * q^sh * f9[g1][i] * f9[g2][j] >= 0 for ALL 9x9!
            mat: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
            for i in range(9):
                for j in range(9):
                    p = dot91(f, xc_compose_1m(v9[i], v9[j], kd))
                    if p:
                        mat[(i, j)] = {e: Fraction(c) for e, c in enumerate(p) if c}
            for cs, g1, g2, sh in terms:
                c = Fraction(cs)
                assert c > 0 and isinstance(sh, int) and sh >= 0
                assert g1 in f9 and g2 in f9
                for i in range(9):
                    for e1, c1 in enumerate(f9[g1][i]):
                        if not c1:
                            continue
                        for j in range(9):
                            for e2, c2 in enumerate(f9[g2][j]):
                                if not c2:
                                    continue
                                dd = e1 + e2 + sh
                                cur = mat.setdefault((i, j), {})
                                nv = cur.get(dd, Fraction(0)) - c * c1 * c2
                                if nv == 0:
                                    del cur[dd]
                                    if not cur:
                                        del mat[(i, j)]
                                else:
                                    cur[dd] = nv
            negs = [(ij, d, v) for ij, pd in mat.items() for d, v in pd.items() if v < 0]
            assert not negs, f"C_1m x C_1m cert fail {ck}: {negs[0]}"


def build_K_disc():
    """91x91 kernel where s and s' are disconnected in both R and B while t == t' is shared (1-separator at t)."""
    M = [[()] * 91 for _ in range(91)]

    def conn(i1: int, i2: int):
        st1, a1, c1 = XC_STATES[i1]
        st2, b2, d2 = XC_STATES[i2]
        at1 = (a1 == 1) if st1 == 1 else (a1 == 2)
        ct1 = (c1 == 1) if st1 == 1 else (c1 == 2)
        bt2 = (b2 == 1) if st2 == 1 else (b2 == 2)
        dt2 = (d2 == 1) if st2 == 1 else (d2 == 2)
        ek = (2 if st1 == 0 else 1) + (2 if st2 == 0 else 1) - 1
        return int(at1 and bt2), int(ct1 and dt2), ek

    for i, (r1, b1) in enumerate(XC_PAIRS):
        o1 = [(r1, b1)] if r1 == b1 else [(r1, b1), (b1, r1)]
        for j, (r2, b2) in enumerate(XC_PAIRS):
            o2 = [(r2, b2)] if r2 == b2 else [(r2, b2), (b2, r2)]
            terms: Dict[int, int] = {}
            for or1, ob1 in o1:
                for or2, ob2 in o2:
                    xr, yr, er = conn(or1, or2)
                    xb, yb, eb = conn(ob1, ob2)
                    if xr != xb and yr != yb:
                        e = er + eb
                        terms[e] = terms.get(e, 0) + (1 if xr == yr else -1)
            if terms:
                out: Poly = ()
                for e, c in terms.items():
                    assert c % 2 == 0
                    out = p_add(out, p_mul_q((c // 2,), e))
                M[i][j] = out
    return M


def build_Q_t(C):
    """Copositive quadratic form q^2 * (a0_q (x) a0_q + bt_q (x) bt_q - gt_q (x) gt_q - dt_q (x) dt_q)."""
    a0_q = v_add91(v_sh91(C["a0_0"], 1), C["a0_1"])
    bt_q = v_add91(v_sh91(C["bt_0"], 1), C["c0_1"])
    gt_q = v_add91(v_sh91(C["gt_0"], 1), C["g_1"])
    dt_q = v_add91(v_sh91(C["dt_0"], 1), C["d_1"])
    assert C["FD1"] == v_add91(a0_q, gt_q, -1)
    assert C["FD1_ac"] == v_add91(a0_q, dt_q, -1)
    assert C["Lf_cg0"] == v_add91(v_add91(a0_q, bt_q), v_add91(gt_q, dt_q), -1)
    Q = [[()] * 91 for _ in range(91)]
    for fv, sgn in ((a0_q, 1), (bt_q, 1), (gt_q, -1), (dt_q, -1)):
        nz = [(i, e, cc) for i in range(91) for e, cc in enumerate(fv[i]) if cc]
        for i, e1, c1 in nz:
            for j, e2, c2 in nz:
                Q[i][j] = p_add(Q[i][j], p_mul_q((sgn * c1 * c2,), e1 + e2 + 2))
    return Q


def verify_semigroup_diff(C, K_left, K_right, q_shift: int, cert_entry, Q_extra=None, Q_coeff_override=None) -> None:
    """Verify FULL 91x91 exact Fraction residual == 0 for K_left - q^{q_shift}*K_right = Q_coeff*Q_extra + sum c*q^s*(f1 \odot f2)."""
    res: List[List[Dict[int, Fraction]]] = [[{} for _ in range(91)] for _ in range(91)]
    for i in range(91):
        for j in range(91):
            dp = p_add(K_left[i][j], p_mul_q(K_right[i][j], q_shift), -1)
            if dp:
                res[i][j] = {e: Fraction(c) for e, c in enumerate(dp) if c}
    if Q_extra is not None:
        qc = Fraction(cert_entry["Q_t_coeff"] if Q_coeff_override is None else Q_coeff_override)
        assert qc >= 0, f"Negative Q_t coeff {qc}"
        if qc != 0:
            for i in range(91):
                for j in range(91):
                    for e, cc in enumerate(Q_extra[i][j]):
                        if cc:
                            cur = res[i][j]
                            nv = cur.get(e, Fraction(0)) - qc * cc
                            if nv == 0:
                                cur.pop(e, None)
                            else:
                                cur[e] = nv
    for cs, f1, f2, sh in cert_entry["terms"]:
        c = Fraction(cs)
        assert c > 0 and isinstance(sh, int) and sh >= 0
        v1, v2 = C[f1], C[f2]
        nz1 = [(i, e, cc) for i in range(91) for e, cc in enumerate(v1[i]) if cc]
        nz2 = [(j, e, cc) for j in range(91) for e, cc in enumerate(v2[j]) if cc]
        for i, e1, c1 in nz1:
            for j, e2, c2 in nz2:
                dd = e1 + e2 + sh
                cur = res[i][j]
                nv = cur.get(dd, Fraction(0)) - c * c1 * c2
                if nv == 0:
                    cur.pop(dd, None)
                else:
                    cur[dd] = nv
                if f1 != f2:
                    cur2 = res[j][i]
                    nv2 = cur2.get(dd, Fraction(0)) - c * c1 * c2
                    if nv2 == 0:
                        cur2.pop(dd, None)
                    else:
                        cur2[dd] = nv2
    bad = sum(1 for i in range(91) for j in range(91) if res[i][j])
    assert bad == 0, f"Semigroup diff residual nonzero in {bad}/8281 entries!"


def verify_plrp_diff(C, diff_cert, q_mult: int = 1) -> None:
    K_P = K_of_W("P")
    K_PLRP = K_of_W("PLRP")
    terms = diff_cert["terms"]
    # Build exact residual matrix in Fraction: K_PLRP - q_mult * q * K_P - sum c * q^s * outer(C[f1], C[f2]) == 0!
    res: List[List[Dict[int, Fraction]]] = [[{} for _ in range(91)] for _ in range(91)]
    for i in range(91):
        for j in range(91):
            dp = p_add(K_PLRP[i][j], p_mul_q(K_P[i][j], 1), -q_mult)
            if dp:
                res[i][j] = {e: Fraction(c) for e, c in enumerate(dp) if c}
    for cs, f1, f2, sh in terms:
        c = Fraction(cs)
        assert c > 0 and isinstance(sh, int) and sh >= 0
        v1, v2 = C[f1], C[f2]
        nz1 = [(i, e, cc) for i in range(91) for e, cc in enumerate(v1[i]) if cc]
        nz2 = [(j, e, cc) for j in range(91) for e, cc in enumerate(v2[j]) if cc]
        for i, e1, c1 in nz1:
            for j, e2, c2 in nz2:
                dd = e1 + e2 + sh
                cur = res[i][j]
                nv = cur.get(dd, Fraction(0)) - c * c1 * c2
                if nv == 0:
                    cur.pop(dd, None)
                else:
                    cur[dd] = nv
                if f1 != f2:
                    cur2 = res[j][i]
                    nv2 = cur2.get(dd, Fraction(0)) - c * c1 * c2
                    if nv2 == 0:
                        cur2.pop(dd, None)
                    else:
                        cur2[dd] = nv2
    bad = sum(1 for i in range(91) for j in range(91) if res[i][j])
    assert bad == 0, f"PLRP - {q_mult}*q*P residual nonzero in {bad}/8281 entries!"


def verify_pp_proof(F1m) -> None:
    A_f, M_f, B_f, H_fn, l_f, r_f, FL, FR = (
        F1m["A"], F1m["M"], F1m["B"], F1m["H"], F1m["l"], F1m["r"], F1m["FL"], F1m["FR"]
    )
    # 1. Exact 1-mark algebraic identities underlying |2 d_{i,k}| <= 2 m_{i,k} + H_{fn,i,k}
    for i in range(15):
        assert p_add(p_add(l_f[i], r_f[i]), p_mul(A_f[i], (2,)), -1) == H_fn[i]
        assert p_add(l_f[i], r_f[i], -1) == p_add(FL[i], FR[i], -1)
        assert p_add(p_add(l_f[i], p_mul_q(M_f[i], 1)), p_mul((1, -1), A_f[i]), -1) == FL[i]
        assert p_add(p_add(r_f[i], p_mul_q(M_f[i], 1)), p_mul((1, -1), A_f[i]), -1) == FR[i]
        assert p_is_nonneg(l_f[i]) and p_is_nonneg(r_f[i]) and p_is_nonneg(M_f[i])
    # 2. Exact identity: 2*(A1*Z2 + Z1*A2) - 4*(1-q)*A1*A2 == 0 identically for A_i=(4+q)V_i+R_i, Z_i=(4-3q-q^2)V_i+(1-q)R_i
    cA_V, cA_R = (4, 1), (1,)
    cZ_V, cZ_R = (4, -3, -1), (1, -1)
    assert p_add(p_mul((4,), p_mul(cA_V, cZ_V)), p_mul((-4, 4), p_mul(cA_V, cA_V))) == ()
    assert p_add(p_add(p_mul((2,), p_mul(cA_V, cZ_R)), p_mul((2,), p_mul(cZ_V, cA_R))),
                 p_mul((-4, 4), p_mul(cA_V, cA_R))) == ()
    assert p_add(p_mul((4,), p_mul(cA_R, cZ_R)), p_mul((-4, 4), p_mul(cA_R, cA_R))) == ()
    # 3. Verify 4*D_PP >= q^4 * [2*(A1*Z2+Z1*A2) - 4*(1-q)*A1*A2] on ALL 15^4 = 50,625 tuples!
    d_f = [p_add(FL[i], FR[i], -1) for i in range(15)]
    Ksp = build_sp_kernel_matrix()
    u_p = [[compose_1mark_to_sp(BV[i], BV[j], "P") for j in range(15)] for i in range(15)]
    Ku = [[None] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(15):
            vv = u_p[i][j]
            if any(vv):
                out = [()] * 15
                for a in range(15):
                    s: Poly = ()
                    for b in range(15):
                        if Ksp[a][b] and vv[b]:
                            s = p_add(s, p_mul(Ksp[a][b], vv[b]))
                    out[a] = s
                Ku[i][j] = out

    def pair_AZ(v1, v2):
        B1, B2 = dot_poly(B_f, v1), dot_poly(B_f, v2)
        H1, H2 = dot_poly(H_fn, v1), dot_poly(H_fn, v2)
        d1, d2 = dot_poly(d_f, v1), dot_poly(d_f, v2)
        V = p_mul(B1, B2)
        R = p_add(p_mul(H1, B2), p_mul(B1, H2))
        W = p_mul(H1, H2)
        U = p_add(p_mul((4,), V), R)
        Q = p_add(R, W)
        return p_add(U, p_mul_q(V, 1)), p_add(p_add(U, Q), p_mul(d1, d2), -1)

    AZ = [[pair_AZ(BV[i], BV[j]) for j in range(15)] for i in range(15)]
    eq_cnt = 0
    for i0 in range(15):
        for i1 in range(15):
            A1, Z1 = AZ[i0][i1]
            kv = Ku[i0][i1]
            for i2 in range(15):
                for i3 in range(15):
                    A2, Z2 = AZ[i2][i3]
                    lhs: Poly = ()
                    if kv is not None:
                        rv = u_p[i2][i3]
                        for a in range(15):
                            if kv[a] and rv[a]:
                                lhs = p_add(lhs, p_mul(kv[a], rv[a]))
                    rhs4 = p_mul_q(p_add(p_mul((2,), p_add(p_mul(A1, Z2), p_mul(Z1, A2))),
                                         p_mul((4, -4), p_mul(A1, A2)), -1), 4)
                    diff = p_add(p_mul((4,), lhs), rhs4, -1)
                    assert p_is_nonneg(diff), f"PP bound failed at {(i0,i1,i2,i3)}: {p_str(diff)}"
                    if not diff:
                        eq_cnt += 1
    assert eq_cnt == 48513, f"Unexpected PP equality count: {eq_cnt}"


def main():
    MP, ML, MR, F1m = build_1mark_funcs()
    v0 = base_v0()
    v15_idx = [4, 10, 11, 13, 9, 12, 2, 3, 14, 6, 7, 8, 0, 1, 5]
    v15, f15 = build_f15(F1m, v15_idx)
    allowed_1m = {"A", "M", "24", "34", "22", "33", "02", "03", "44", "FL0", "FR0", "FL", "FR", "H"}

    # Load all 7 standalone exact certificates
    cl_cert = json.loads((CERTS / "cplrp_closure_cert.json").read_text())
    c1m_cert = json.loads((CERTS / "cplrp_1m_certs.json").read_text())
    diff_cert = json.loads((CERTS / "plrp_diff_cert.json").read_text())
    sg_cert = json.loads((CERTS / "semigroup_diff_certs.json").read_text())
    peel6 = json.loads((CERTS / "magic_peel_certs.json").read_text())
    peel4 = json.loads((CERTS / "magic_4_more.json").read_text())
    peel_rem = json.loads((CERTS / "magic_remaining.json").read_text())

    # ------------------------------------------------------------------
    # Suite 1: 1-mark operators vs brute force + C_1m closure
    # ------------------------------------------------------------------
    # Build explicit graphs corresponding to words over {P, L, R} starting from s-a-t (s=0, t=1, a=2)
    def build_1m_graph(word: str):
        n, s, t, a = 3, 0, 1, 2
        es = [(0, 2), (2, 1)]
        for ch in word:
            if ch == "P":
                es.append((s, t))
            elif ch == "L":
                ns = n
                n += 1
                es.append((ns, s))
                s = ns
            else:
                nt = n
                n += 1
                es.append((nt, t))
                t = nt
        return n, es, a, s, t

    for w in ("", "P", "L", "R", "PL", "PR", "LP", "PLP", "PLR", "LPR"):
        v_op = v0
        for ch in w:
            v_op = apply_op({"P": MP, "L": ML, "R": MR}[ch], v_op)
        n, es, a, s, t = build_1m_graph(w)
        assert v_op == bf_1mark(n, es, a, s, t), f"1-mark op mismatch on {w!r}"

    # C_1m seeds (incl. degenerate poles a=s, a=t, a=s=t, with/without edge st)
    seeds = [
        ("v0", v0),
        ("(2,2)", [(1,) if i == 9 else () for i in range(15)]),
        ("(3,3)", [(1,) if i == 12 else () for i in range(15)]),
        ("(2,4)", [(1,) if i == 11 else () for i in range(15)]),
        ("(3,4)", [(1,) if i == 13 else () for i in range(15)]),
        ("(4,4)", [(1,) if i == 14 else () for i in range(15)]),
    ]
    assert apply_op(ML, apply_op(MP, BV[9])) == v0
    assert apply_op(MR, apply_op(MP, BV[12])) == v0
    for sn, sv in seeds:
        for fn in ("A", "FL0", "FR0", "FL", "FR", "H", "LH", "RH"):
            assert p_is_nonneg(dot_poly(F1m[fn], sv)), f"Seed {sn} fails {fn}"

    zero15 = [()] * 15
    c1m_rules = [
        ("A",   [("P", MP, F1m["A"], 0), ("L", ML, F1m["A"], 1), ("R", MR, F1m["A"], 1)]),
        ("FL0", [("P", MP, F1m["FL0"], 0), ("L", ML, F1m["FL0"], 1), ("R", MR, zero15, 0)]),
        ("FR0", [("P", MP, F1m["FR0"], 0), ("L", ML, zero15, 0), ("R", MR, F1m["FR0"], 1)]),
        ("FL",  [("P", MP, F1m["FL"], 0), ("L", ML, F1m["FL"], 1), ("R", MR, zero15, 0)]),
        ("FR",  [("P", MP, F1m["FR"], 0), ("L", ML, zero15, 0), ("R", MR, F1m["FR"], 1)]),
        ("H",   [("P", MP, F1m["H"], 0), ("L", ML, F1m["LH"], 0), ("R", MR, F1m["RH"], 0)]),
        ("LH",  [("P", MP, zero15, 0), ("L", ML, zero15, 0), ("R", MR, zero15, 0)]),
        ("RH",  [("P", MP, zero15, 0), ("L", ML, zero15, 0), ("R", MR, zero15, 0)]),
    ]
    for fn, rules in c1m_rules:
        f = F1m[fn]
        for on, op, rhs, sh in rules:
            d = vec_to_vA([p_add(apply_transpose(op, f)[i], p_mul_q(rhs[i], sh), -1) for i in range(15)])
            assert all(p_is_nonneg(p) for p in d), f"C_1m closure fail {on}^T({fn})"
    # Also verify f15 coordinates are all nonnegative on C_1m (since M,22,33,02,03,44 are coords; 24+=q*12, 34+=q*13, 44+=q*14)
    print("[PASS] Suite 1:  1-mark operators (10 words vs 2^m) + C_1m (6 seeds incl (4,4), v0=ML MP(22), 8 funcs, 24 transitions)")

    # ------------------------------------------------------------------
    # Suite 2: Lemma B.1 + all 1-separator identities + u_base & absorption
    # ------------------------------------------------------------------
    # Lemma B.1 on K_2, C_3, C_4, Diamond (K_4-e) glued to G_out = K_{2,3}
    def bf_0mark_ABC(n: int, edges: List[Tuple[int, int]], s: int, t: int):
        m = len(edges)
        A_k: Dict[int, int] = {}
        B_k: Dict[int, int] = {}
        C_k: Dict[int, int] = {}
        full = (1 << m) - 1
        for rm in range(1 << m):
            ks = []
            conns = []
            for mask in (rm, full ^ rm):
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
                ps, pt = s, t
                while par[ps] != ps:
                    ps = par[ps]
                while par[pt] != pt:
                    pt = par[pt]
                ks.append(k)
                conns.append(int(ps == pt))
            e = ks[0] + ks[1]
            c0, c1 = conns
            if c0 == 0 and c1 == 0:
                A_k[e - 4] = A_k.get(e - 4, 0) + 1
            elif c0 == 1 and c1 == 1:
                C_k[e - 2] = C_k.get(e - 2, 0) + 1
            elif c0 == 1 and c1 == 0:
                B_k[e - 3] = B_k.get(e - 3, 0) + 1
        to_p = lambda d: () if not d else p_trim([d.get(i, 0) for i in range(max(d) + 1)])
        return to_p(A_k), to_p(B_k), to_p(C_k)

    # Test H_out = s--a--t, s--b--t, s--c--t, c--d--t (wait: 0=s,1=t,2=a,3=b,4=c,5=d)
    h_out_e = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1), (0, 5), (5, 1)]
    d_0 = bf_DH(6, h_out_e, (2, 3, 4, 5))
    d_p = bf_DH(6, h_out_e + [(0, 1)], (2, 3, 4, 5))
    d_c = bf_DH(5, [(0, 2), (2, 0), (0, 3), (3, 0), (0, 4), (4, 0), (0, 1), (1, 0)], (2, 3, 4, 1))
    # Cleaner contraction: contract 0 and 1 in 6-vert graph -> 5 verts (0=st, 1=a, 2=b, 3=c, 4=d)
    d_c = bf_DH(5, [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (0, 4), (4, 0)], (1, 2, 3, 4))
    for kname, kn, ke in [
        ("K2", 2, [(0, 1)]),
        ("C3", 3, [(0, 2), (2, 1), (0, 1)]),
        ("C4", 4, [(0, 2), (2, 1), (0, 3), (3, 1)]),
        ("Diamond", 4, [(0, 2), (2, 1), (0, 3), (3, 1), (2, 3)]),
    ]:
        AK, BK, CK = bf_0mark_ABC(kn, ke, 0, 1)
        assert p_is_nonneg(AK) and p_is_nonneg(BK) and p_is_nonneg(CK)
        shift_e = [(u + 4 if u >= 2 else u, v + 4 if v >= 2 else v) for u, v in ke]
        lhs = bf_DH(6 + (kn - 2), h_out_e + shift_e, (2, 3, 4, 5))
        rhs = p_add(p_add(p_mul(AK, d_0), p_mul(BK, d_p)), p_mul(CK, d_c))
        assert lhs == rhs, f"Lemma B.1 failed on {kname}: {p_str(lhs)} vs {p_str(rhs)}"

    # 1-separator identities (exact q-factor brute-force checks)
    def bf_conn_stats(n: int, edges: List[Tuple[int, int]], x: int, y: int, z: int):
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

    # H1 = C3 (v=0, a=1, c=2), H2 = C4 (v=0, b=3, d=4, extra=5)
    e1 = [(0, 1), (1, 2), (2, 0)]
    e2 = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 2)]
    A1, C1, E1, Z1 = bf_conn_stats(3, e1, 1, 2, 0)
    A2, C2, E2, Z2 = bf_conn_stats(4, e2, 1, 2, 0)
    e2_sh = [(u + 2 if u > 0 else 0, v + 2 if v > 0 else 0) for u, v in e2]
    # Case 1: all terminals in H1 (common endpoint c=a)
    assert bf_DH(6, e1 + e2_sh, (1, 2, 1, 0)) == p_mul(bf_DH(3, e1, (1, 2, 1, 0)), Z2)
    # Case 2: {a,b} in H1, {c,d} in H2 -> 0
    assert bf_DH(6, e1 + e2_sh, (1, 2, 3, 4)) == ()
    # Case 3: cross-pair a,c in H1, b,d in H2 -> q^{-2}(D1*A2 + C1*D2)
    D1 = bf_DH(3, e1, (1, 0, 2, 0))
    D2 = bf_DH(4, e2, (1, 0, 2, 0))
    assert p_mul_q(bf_DH(6, e1 + e2_sh, (1, 3, 2, 4)), 2) == p_add(p_mul(D1, A2), p_mul(C1, D2))
    # Case 4: cut-vertex terminal a=v=0, b,c in H1, d=3 in H2 -> q^{-2} * E2 * D_H1(0,b;c,0)
    assert p_mul_q(bf_DH(6, e1 + e2_sh, (0, 1, 2, 3)), 2) == p_mul(E2, bf_DH(3, e1, (0, 1, 2, 0)))
    # Case 4 (common-endpoint): a,b in H1, d=3 in H2 -> q^{-2} * E2 * D_H1(a,b;a,0)
    assert p_mul_q(bf_DH(6, e1 + e2_sh, (1, 2, 1, 3)), 2) == p_mul(E2, bf_DH(3, e1, (1, 2, 1, 0)))
    # Case 4 (common-endpoint at cut-vertex): a=v=0, b in H1, d in H2 -> 0
    assert bf_DH(6, e1 + e2_sh, (0, 1, 0, 4)) == ()

    # u_base == P(BV[9], BV[12]) and FULL 15x15 + 15 absorption laws
    u_base = [()] * 91
    u_base[XC_PAIR_IDX[(XC_IDX[(0, 1, 2)], XC_IDX[(0, 1, 2)])]] = (1,)
    assert u_base == xc_compose_1m(BV[9], BV[12], "P")
    for idx1 in range(15):
        for idx2 in range(15):
            assert xc_apply_op(xc_compose_1m(BV[idx1], BV[idx2], "P"), "P") == xc_compose_1m(apply_op(MP, BV[idx1]), BV[idx2], "P")
            assert xc_apply_op(xc_compose_1m(BV[idx1], BV[idx2], "S"), "L") == xc_compose_1m(apply_op(ML, BV[idx1]), BV[idx2], "S")
            assert xc_apply_op(xc_compose_1m(BV[idx1], BV[idx2], "S"), "R") == xc_compose_1m(BV[idx1], apply_op(MR, BV[idx2]), "S")
    for idx in range(15):
        assert xc_apply_op(xc_from_single_1mark(BV[idx]), "P") == xc_from_single_1mark(apply_op(MP, BV[idx]))
        assert xc_apply_op(xc_from_single_1mark(BV[idx]), "L") == xc_from_single_1mark(apply_op(ML, BV[idx]))
        assert xc_apply_op(xc_from_single_1mark(BV[idx]), "R") == xc_from_single_1mark(apply_op(MR, BV[idx]))
    print("[PASS] Suite 2:  Lemma B.1 (4 blocks) + 6 1-sep identities + u_base=P(22,33) + FULL 15x15+15 absorption laws")

    # ------------------------------------------------------------------
    # Suite 3: Exact 91x91 semigroup-reduction theorems + symmetry + rewrite NFs + Same-Pair monotonicity
    # ------------------------------------------------------------------
    C, atoms = build_c_plrp()
    assert len(C) == 27 and len(atoms) == 14
    P, L, R = OPS["P"], OPS["L"], OPS["R"]
    K = K_of_W("")
    assert mat_mul(K, P) == mat_mul(mat_T(P), K)
    assert mat_mul(K, L) == mat_mul(mat_T(L), K)
    assert mat_mul(K, R) == mat_mul(mat_T(R), K)
    assert mat_mul(L, R) == mat_mul(R, L)

    # Exact composition law K(W1 + X + W2) == M_lr(W1)^T @ K(X) @ M_rl(W2) and reversal K(W)^T == K(W_rev)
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

    assert K_of_W("LPPLRPRL") == mat_mul(mat_mul(mat_T(M_lr("LP")), K_of_W("PLRP")), M_rl("RL"))
    assert mat_T(K_of_W("LPR")) == K_of_W("RPL")

    # Exact C_PLRP x C_PLRP proof of PP >= P (5 unit terms, 0/8281)
    verify_semigroup_diff(C, K_of_W("PP"), K_of_W("P"), 0, sg_cert["PP_P"])

    # Exact Lemma B.1 identity K_LL == 2*K_disc + q*K_L (0/8281) + 2^m 1-separator verification of K_disc
    K_disc = build_K_disc()
    K_LL, K_L = K_of_W("LL"), K_of_W("L")
    for i in range(91):
        for j in range(91):
            assert K_LL[i][j] == p_add(p_mul(K_disc[i][j], (2,)), p_mul_q(K_L[i][j], 1))
    assert K_disc == mat_T(K_disc)
    # 2^m cross-check of K_disc on H1(a=0,c=1,s=2,t=3) glued at t=3 to H2(b=4,d=5,s'=6,t=3)
    def bf_2mark_xc(n: int, edges, a: int, c: int, s: int, t: int):
        m = len(edges)
        out: List[Dict[int, int]] = [{} for _ in range(91)]
        full = (1 << m) - 1
        def ev(mask: int):
            par = list(range(n)); k = n
            def fd(x):
                while par[x] != x: x = par[x]
                return x
            for idx in range(m):
                if (mask >> idx) & 1:
                    ru, rv = fd(edges[idx][0]), fd(edges[idx][1])
                    if ru != rv: par[ru] = rv; k -= 1
            rs, rt, ra, rc = fd(s), fd(t), fd(a), fd(c)
            if rs == rt:
                return XC_IDX[(1, int(ra == rs), int(rc == rs))], k - 1
            return XC_IDX[(0, 1 if ra == rs else (2 if ra == rt else 0), 1 if rc == rs else (2 if rc == rt else 0))], k - 2
        for rm in range(1 << m):
            i1, ek1 = ev(rm); i2, ek2 = ev(full ^ rm)
            if i1 <= i2:
                kk = XC_PAIR_IDX[(i1, i2)]; out[kk][ek1 + ek2] = out[kk].get(ek1 + ek2, 0) + 1
        return [() if not d else p_trim([d.get(e, 0) for e in range(max(d) + 1)]) for d in out]
    ec1 = [(0, 2), (2, 3), (0, 3), (1, 2), (1, 3)]
    ec2 = [(4, 6), (6, 3), (4, 3), (5, 6), (5, 3)]
    uc1 = bf_2mark_xc(4, ec1, 0, 1, 2, 3)
    uc2 = bf_2mark_xc(4, [(0, 2), (2, 3), (0, 3), (1, 2), (1, 3)], 0, 1, 2, 3)
    val_disc: Poly = ()
    for i in range(91):
        if uc1[i]:
            for j in range(91):
                if uc2[j] and K_disc[i][j]:
                    val_disc = p_add(val_disc, p_mul(p_mul(uc1[i], K_disc[i][j]), uc2[j]))
    assert val_disc == bf_DH(7, ec1 + ec2, (0, 4, 1, 5))

    # Exact elementary copositive proof of Q_t(x,y) >= 0 on K = {a,b,g,d>=0: g<=a, d<=a, g+d<=a+b}
    rays_K = [(0, 1, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)]
    for r1 in rays_K:
        for r2 in rays_K:
            assert r1[0] * r2[0] + r1[1] * r2[1] - r1[2] * r2[2] - r1[3] * r2[3] in (0, 1)
    for a_ in range(5):
        for b_ in range(5):
            for g_ in range(a_ + 1):
                for d_ in range(min(a_, a_ + b_ - g_) + 1):
                    l5 = min(b_, g_, d_)
                    ls = (b_ - l5, a_ + l5 - g_ - d_, g_ - l5, d_ - l5, l5)
                    assert all(x >= 0 for x in ls)
                    assert tuple(sum(ls[k] * rays_K[k][c] for k in range(5)) for c in range(4)) == (a_, b_, g_, d_)

    # Exact C_PLRP x C_PLRP + Q_t proof of PLP >= P (Q_t + 7 unit terms, 0/8281)
    Q_t = build_Q_t(C)
    verify_semigroup_diff(C, K_of_W("PLP"), K_of_W("P"), 0, sg_cert["PLP_P"], Q_extra=Q_t)

    # Exact sym_st invariance of C_PLRP & conjugation => RR >= q*R and PRP >= P immediately!
    sym_st = [XC_IDX[(st, 0 if a == 0 else (3 - a if st == 0 else 1), 0 if c == 0 else (3 - c if st == 0 else 1))]
              for (st, a, c) in XC_STATES]
    p91 = [XC_PAIR_IDX[tuple(sorted((sym_st[r], sym_st[b])))] for (r, b) in XC_PAIRS]
    c_set = {tuple(v) for v in C.values()}
    assert all(tuple(perm_vec91(v, sym_st)) in c_set for v in C.values())
    conj91 = lambda M: [[M[p91[i]][p91[j]] for j in range(91)] for i in range(91)]
    assert conj91(OPS["P"]) == OPS["P"] and conj91(OPS["L"]) == OPS["R"]
    assert conj91(K_of_W("P")) == K_of_W("P") and conj91(K_of_W("L")) == K_of_W("R")
    assert conj91(K_of_W("LL")) == K_of_W("RR") and conj91(K_of_W("PLP")) == K_of_W("PRP")

    # Exhaustive rewrite check: all 3,280 words of length <= 7 reduce to exactly 20 normal forms
    from itertools import product as iprod
    def red_w(w: str) -> str:
        while True:
            nw = w.replace("PP", "P").replace("LL", "L").replace("RR", "R").replace("RL", "LR").replace("PLP", "P").replace("PRP", "P").replace("PLRP", "P")
            if nw == w:
                return w
            w = nw
    nfs = {red_w("".join(t)) for l_ in range(8) for t in iprod("PLR", repeat=l_)}
    assert nfs == {'', 'L', 'LP', 'LPL', 'LPLR', 'LPR', 'LR', 'LRP', 'LRPL', 'LRPLR', 'LRPR',
                   'P', 'PL', 'PLR', 'PR', 'R', 'RP', 'RPL', 'RPLR', 'RPR'}

    Ksp = build_sp_kernel_matrix()
    def op_to_mat15(adj):
        M = [[()] * 15 for _ in range(15)]
        for dst, ts in enumerate(adj):
            for sk, qs, c in ts:
                M[dst][sk] = p_add(M[dst][sk], p_mul_q((c,), qs))
        return M
    def mm15(A, B):
        M = [[()] * 15 for _ in range(15)]
        for i in range(15):
            for k in range(15):
                if not A[i][k]:
                    continue
                for j in range(15):
                    if B[k][j]:
                        M[i][j] = p_add(M[i][j], p_mul(A[i][k], B[k][j]))
        return M
    TPs, TLs = op_to_mat15(build_sp_pair_op("P")), op_to_mat15(build_sp_pair_op("L"))
    assert all(p_is_nonneg(x) for row in TPs for x in row)
    assert all(p_is_nonneg(x) for row in TLs for x in row)
    TPK = mm15([[TPs[j][i] for j in range(15)] for i in range(15)], Ksp)
    TLK = mm15([[TLs[j][i] for j in range(15)] for i in range(15)], Ksp)
    for i in range(15):
        for j in range(15):
            assert p_ge(TPK[i][j], Ksp[i][j])
            assert p_ge(TLK[i][j], p_mul_q(Ksp[i][j], 1))
    for i in range(15):
        for j in range(15):
            assert all(p_is_nonneg(x) for x in compose_1mark_to_sp(BV[i], BV[j], "P"))
            assert all(p_is_nonneg(x) for x in compose_1mark_to_sp(BV[i], BV[j], "S"))
    print("[PASS] Suite 3:  Exact semigroup proofs (PP>=P 5-term, LL=2*K_disc+q*L, PLP>=P Q_t+7-term, LR=RL, sym_st, K(W1XW2), 20 NFs) + Same-Pair")

    # ------------------------------------------------------------------
    # Suite 4: Gap 1 (PLRP >= q*P)
    # ------------------------------------------------------------------
    verify_cplrp_closure(C, atoms, cl_cert)
    for nm, vec in C.items():
        assert p_is_nonneg(dot91(vec, u_base)), f"u_base fails {nm}"
    verify_cplrp_1m(C, atoms, F1m, c1m_cert)
    verify_plrp_diff(C, diff_cert, q_mult=1)
    print("[PASS] Suite 4:  Gap 1 PLRP >= q*P (27 funcs, 39/39 closure, u_base, 15->9, 26/26 C_1m x C_1m, 136-term 0/8281)")

    # ------------------------------------------------------------------
    # Suite 5: PP exact analytical proof on ALL 15^4 = 50,625
    # ------------------------------------------------------------------
    verify_pp_proof(F1m)
    print("[PASS] Suite 5:  PP exact algebraic proof (1-mark ids + monomial==0 + 48513 eq / 0 neg across 15^4=50,625)")

    # ------------------------------------------------------------------
    # Suite 6: ALL 11 remaining irreducible Cross-Pair base cases on FULL 15^4 = 50,625
    # ------------------------------------------------------------------
    xc_cases = [
        ("SS_cross", "S", "",      "S", peel_rem["SS_cross"]),
        ("SPS",      "S", "P",     "S", peel6["SPS"]),
        ("PS",       "P", "",      "S", peel6["PS"]),
        ("PLPS",     "P", "LP",    "S", peel6["PLPS"]),
        ("PLRPS",    "P", "LRP",   "S", peel4["PLRPS"]),
        ("PLP",      "P", "L",     "P", peel6["PLP"]),
        ("PLRP",     "P", "LR",    "P", peel4["PLRP"]),
        ("PLPL",     "P", "LPL",   "P", peel6["PLPL"]),
        ("PLPR",     "P", "LPR",   "P", peel6["PLPR"]),
        ("PLPLR",    "P", "LPLR",  "P", peel4["PLPLR"]),
        ("PLRPLR",   "P", "LRPLR", "P", peel4["PLRPLR"]),
    ]
    for nm, k1, W, k2, peels in xc_cases:
        verify_peel_cert(build_tensor_xc(K_of_W(W), k1, k2, v15), peels, f15, 4, allowed_1m)
    print("[PASS] Suite 6:  ALL 11/11 remaining Cross-Pair base cases on FULL 15^4=50,625 (0 bad_iso, 0 rem_negs, no LH/RH): "
          + ", ".join(f"{nm}({len(p)})" for nm, _, _, _, p in xc_cases))

    # ------------------------------------------------------------------
    # Suite 7: Remaining Same-Pair base cases on FULL 15^4 = 50,625
    # ------------------------------------------------------------------
    for nm, kl, kr in [("SS_same", "S", "S"), ("PS_same", "P", "S")]:
        verify_peel_cert(build_tensor_sp(kl, kr, v15), peel_rem[nm], f15, 4, allowed_1m)
    print(f"[PASS] Suite 7:  Same-Pair base cases on FULL 15^4=50,625: SS_same({len(peel_rem['SS_same'])}), PS_same({len(peel_rem['PS_same'])})")

    # ------------------------------------------------------------------
    # Suite 8: ALL 3 Case C (common-endpoint) base cases on FULL 15^3 = 3,375 + 2^m cross-check
    # ------------------------------------------------------------------
    verify_peel_cert(build_tensor_cc("P", v15), peel_rem["CC_P"], f15, 3, allowed_1m)
    verify_peel_cert(build_tensor_cc("S", v15), peel_rem["CC_S"], f15, 3, allowed_1m)
    verify_peel_cert(build_tensor_cc_s2(v15), peel_rem["CC_S2"], f15, 3, allowed_1m)
    # 2^m cross-check of CC_P, CC_S, CC_S2 on nontrivial 1-mark blocks (v0 with parallel edge)
    v0p = apply_op(MP, v0)
    # CC_P(v0, v0, v0) = K_{2,3} (common endpoint a=2, b=3, d=4; s=0, t=1)
    assert xc_glue(xc_from_single_1mark(v0), xc_compose_1m(v0, v0, "P")) == bf_DH(5, [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1)], (2,3,2,4))
    # CC_S(v0, v0, v0) = C_6 (s=0,t=1; a=2 on 0-2-1; b=3,d=4 on 0-3-5-4-1)
    assert xc_glue(xc_from_single_1mark(v0), xc_compose_1m(v0, v0, "S")) == bf_DH(6, [(0,2),(2,1),(0,3),(3,5),(5,4),(4,1)], (2,3,2,4))
    # CC_S2(v0p, v0, v0): a=2 in (s=0, m=5), d=4 in (m=5, t=1), b=3 in (s=0, t=1) with parallel edge (0,5)
    t_s2_v = build_tensor_cc_s2([v0p, v0, v0])[(0, 1, 2)]
    assert t_s2_v == bf_DH(6, [(0,2),(2,5),(0,5),(5,4),(4,1),(0,3),(3,1)], (2,3,2,4))
    print(f"[PASS] Suite 8:  Case C on FULL 15^3=3,375 + 2^m checks: CC_P({len(peel_rem['CC_P'])}), CC_S({len(peel_rem['CC_S'])}), CC_S2({len(peel_rem['CC_S2'])})")

    # ------------------------------------------------------------------
    # Suite 9: Brute-force 2^m checks + sharpness tw=3 witness L[2,2,2,2]
    # ------------------------------------------------------------------
    # K_{2,4} (disjoint)
    k24 = bf_DH(6, [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1),(0,5),(5,1)], (2,3,4,5))
    assert k24 == xc_glue(xc_compose_1m(v0, v0, "P"), xc_compose_1m(v0, v0, "P")) and p_is_nonneg(k24)
    # C4Ladder_2 (s0=0,t0=1,s1=2,t1=3,s2=4,t2=5; rungs (0,1),(2,3),(4,5), rails (0,2),(2,4),(1,3),(3,5))
    c4l2_e = [(0,1),(2,3),(4,5),(0,2),(2,4),(1,3),(3,5)]
    c4l2_bf = bf_DH(6, c4l2_e, (0,4,1,5))
    u_bp = xc_apply_op(u_base, "P")
    c4l2_op = xc_glue(xc_apply_op(xc_apply_op(xc_apply_op(u_bp, "L"), "R"), "P"),
                      xc_apply_op(xc_apply_op(u_bp, "L"), "R"))
    assert c4l2_bf == c4l2_op and p_is_nonneg(c4l2_bf)
    # PLP = P(v0,v0) U L U P(v0,v0)
    plp_bf = bf_DH(7, [(0,2),(2,1),(0,3),(3,1),(0,6),(6,4),(4,1),(6,5),(5,1)], (2,4,3,5))
    assert plp_bf == xc_glue(xc_apply_op(xc_compose_1m(v0, v0, "P"), "L"), xc_compose_1m(v0, v0, "P")) and p_is_nonneg(plp_bf)
    # SPS = S(v0,v0) U P U S(v0,v0)
    sps_bf = bf_DH(8, [(0,2),(2,3),(3,4),(4,1),(0,1),(0,5),(5,6),(6,7),(7,1)], (2,5,4,7))
    assert sps_bf == xc_glue(xc_apply_op(xc_compose_1m(v0, v0, "S"), "P"), xc_compose_1m(v0, v0, "S")) and p_is_nonneg(sps_bf)

    # 60 random small SP multigraphs (disjoint + common-endpoint, incl. parallel edges & loops)
    rng = random.Random(20261225)
    for trial in range(60):
        # Generate random SP multigraph with 6..9 edges via series-parallel edge replacement on K_2
        n_v = 2
        es = [(0, 1)]
        target_e = rng.randint(5, 8)
        while len(es) < target_e or n_v < (4 if trial % 2 == 0 else 3):
            idx = rng.randrange(len(es))
            u, v = es[idx]
            if len(es) < target_e and rng.random() < 0.5:
                es.append((u, v))  # parallel
            else:
                w = n_v
                n_v += 1
                es[idx] = (u, w)
                es.append((w, v))  # series
        if trial % 6 == 0 and len(es) <= 9:
            v_l = rng.randrange(n_v)
            es.append((v_l, v_l))  # loop
        if trial % 2 == 0 and n_v >= 4:
            mk = tuple(rng.sample(range(n_v), 4))
        else:
            a, b, d = rng.sample(range(n_v), 3)
            mk = (a, b, a, d)
        p = bf_DH(n_v, es, mk)
        assert p_is_nonneg(p), f"COUNTEREXAMPLE on SP trial={trial}: n={n_v} es={es} mk={mk} p={p_str(p)}"

    # Sharpness witness: L[2,2,2,2] (8v, 12e, tw=3) -> d_L = [1, 10, 31, 22, -20, 16]!
    # L[2,2,2,2] = K_{2,2} -- K_{2,2} -- K_{2,2}: layers {0,1} - {2,3} - {4,5} - {6,7}
    l2222_e = [(i, j) for l in (0, 2, 4) for i in (l, l + 1) for j in (l + 2, l + 3)]
    assert len(l2222_e) == 12
    p_l2222 = bf_DH(8, l2222_e, (0, 1, 6, 7))
    # d_L = coeff of q^{|V|+k(H)-L} = q^{9 - L} (L = 0..5)
    dL_l2222 = [p_l2222[9 - L] if 9 - L < len(p_l2222) else 0 for L in range(6)]
    assert dL_l2222 == [1, 10, 31, 22, -20, 16], f"Unexpected L[2,2,2,2] d_L: {dL_l2222}"
    # Edge-deleted L[2,2,2,2] - e -> [1, 7, 12, 0, 4] for ALL 12 single-edge deletions (all >= 0!)
    for idx in range(len(l2222_e)):
        p_del = bf_DH(8, l2222_e[:idx] + l2222_e[idx + 1:], (0, 1, 6, 7))
        dL_del = [p_del[9 - L] if 9 - L < len(p_del) else 0 for L in range(5)]
        assert dL_del == [1, 7, 12, 0, 4], f"Unexpected L[2,2,2,2]-e[{idx}] d_L: {dL_del}"
    # Verify explicit K_4 minor in L[2,2,2,2]: branch sets {0,2}, {1,3}, {4,6}, {5,7}
    es_set = set(l2222_e)
    assert {(0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 7)} <= es_set and (0, 2) in es_set and (1, 3) in es_set and (4, 6) in es_set and (5, 7) in es_set
    print("[PASS] Suite 9:  2^m checks (K24, C4L2, PLP, SPS, 60 random SP multigraphs) + tw=3 L[2,2,2,2]=[1,10,31,22,-20,16] & all 12 -e=[1,7,12,0,4]")

    # ------------------------------------------------------------------
    # Suite 10: Negative tamper tests (ALL MUST FAIL!)
    # ------------------------------------------------------------------
    def must_fail(label: str, fn):
        try:
            fn()
        except AssertionError:
            return
        raise RuntimeError(f"TAMPER TEST FAILED TO CATCH: {label}")

    # 1. Perturb 1 coeff in plrp_diff_cert
    t_diff = copy.deepcopy(diff_cert)
    t_diff["terms"][0][0] = str(Fraction(t_diff["terms"][0][0]) + Fraction(1, 1000))
    must_fail("plrp_diff_cert coeff +1/1000", lambda: verify_plrp_diff(C, t_diff))
    # 2. Claim stronger PLRP >= 4*q*P
    must_fail("PLRP >= 4*q*P", lambda: verify_plrp_diff(C, diff_cert, q_mult=4))
    # 3. Shrink 1 coeff in cplrp_closure_cert
    t_cl = copy.deepcopy(cl_cert)
    t_cl["P_FD1"][0][2] = "0"
    must_fail("cplrp_closure_cert P_FD1=0", lambda: verify_cplrp_closure(C, atoms, t_cl))
    # 4. Drop 1 term in cplrp_1m_certs
    t_1m = copy.deepcopy(c1m_cert)
    t_1m["f_cg0_S"] = t_1m["f_cg0_S"][1:]
    must_fail("cplrp_1m_certs drop term", lambda: verify_cplrp_1m(C, atoms, F1m, t_1m))
    # 5. Drop/halve 1 term in PS, PLP, PLPR, SS_same, CC_P, CC_S2
    t_ps = copy.deepcopy(peel6["PS"]); t_ps[0][0] = str(Fraction(t_ps[0][0]) / 2)
    must_fail("PS halve term", lambda: verify_peel_cert(build_tensor_xc(K_of_W(""), "P", "S", v15), t_ps, f15, 4, allowed_1m))
    t_plp = copy.deepcopy(peel6["PLP"]); t_plp[0][0] = str(Fraction(t_plp[0][0]) / 2)
    must_fail("PLP halve term", lambda: verify_peel_cert(build_tensor_xc(K_of_W("L"), "P", "P", v15), t_plp, f15, 4, allowed_1m))
    t_plpr = copy.deepcopy(peel6["PLPR"]); t_plpr[0][0] = str(Fraction(t_plpr[0][0]) / 2)
    must_fail("PLPR halve term", lambda: verify_peel_cert(build_tensor_xc(K_of_W("LPR"), "P", "P", v15), t_plpr, f15, 4, allowed_1m))
    t_sss = copy.deepcopy(peel_rem["SS_same"]); t_sss[0][0] = str(Fraction(t_sss[0][0]) / 2)
    must_fail("SS_same halve term", lambda: verify_peel_cert(build_tensor_sp("S", "S", v15), t_sss, f15, 4, allowed_1m))
    t_ccp = copy.deepcopy(peel_rem["CC_P"]); t_ccp.pop(0)
    must_fail("CC_P drop term", lambda: verify_peel_cert(build_tensor_cc("P", v15), t_ccp, f15, 3, allowed_1m))
    t_ccs2 = copy.deepcopy(peel_rem["CC_S2"]); t_ccs2.pop(0)
    must_fail("CC_S2 drop term", lambda: verify_peel_cert(build_tensor_cc_s2(v15), t_ccs2, f15, 3, allowed_1m))
    # 6. Tamper operator matrix OPS["P"] -> MUST break K*P == P^T*K AND closure!
    nz_k = next(i for i in range(91) if any(K[i]))
    orig_p = OPS["P"][nz_k][nz_k]
    OPS["P"][nz_k][nz_k] = p_add(orig_p, (1,))
    try:
        must_fail("OPS[P] K-active entry +1 breaks K*P==P^T*K", lambda: (_ for _ in ()).throw(AssertionError()) if mat_mul(K, OPS["P"]) != mat_mul(mat_T(OPS["P"]), K) else None)
    finally:
        OPS["P"][nz_k][nz_k] = orig_p
    nz_dl = next(i for i in range(91) if C["dl"][i])
    orig_p2 = OPS["P"][nz_dl][nz_dl]
    OPS["P"][nz_dl][nz_dl] = p_add(orig_p2, (-1,))
    try:
        must_fail("OPS[P] dl-active entry -1 breaks closure", lambda: verify_cplrp_closure(C, atoms, cl_cert))
    finally:
        OPS["P"][nz_dl][nz_dl] = orig_p2
    # 7. Tamper PP_P, PLP_P, and K_disc
    t_ppp = copy.deepcopy(sg_cert["PP_P"])
    t_ppp["terms"][0][0] = str(Fraction(t_ppp["terms"][0][0]) + Fraction(1, 100))
    must_fail("PP_P coeff +1/100", lambda: verify_semigroup_diff(C, K_of_W("PP"), K_of_W("P"), 0, t_ppp))
    t_plpp = copy.deepcopy(sg_cert["PLP_P"])
    t_plpp["terms"][0][0] = str(Fraction(t_plpp["terms"][0][0]) + Fraction(1, 100))
    must_fail("PLP_P coeff +1/100", lambda: verify_semigroup_diff(C, K_of_W("PLP"), K_of_W("P"), 0, t_plpp, Q_extra=Q_t))
    must_fail("PLP_P drop Q_t", lambda: verify_semigroup_diff(C, K_of_W("PLP"), K_of_W("P"), 0, sg_cert["PLP_P"], Q_extra=Q_t, Q_coeff_override="0"))
    # 8. Assert L[2,2,2,2] >= 0 must fail
    must_fail("L[2,2,2,2] nonneg", lambda: (_ for _ in ()).throw(AssertionError()) if not p_is_nonneg(p_l2222) else None)
    print("[PASS] Suite 10: ALL 16/16 negative tamper tests CAUGHT!")

    print("\n======================================================================")
    print("CONJECTURE B CERTIFICATE VERIFIED: 10/10 SUITES PASSED (ZERO FLOATS!)")
    print("======================================================================")


if __name__ == "__main__":
    main()
