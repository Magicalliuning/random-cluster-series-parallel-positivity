#!/usr/bin/env python3
"""
Exact Z[q] exploration of 1-terminal SP operator semigroup <M_P, M_L, M_R>
and 4-terminal / common-endpoint SP skeletons.
Zero floating point.
"""
from __future__ import annotations
from collections import deque
from typing import Dict, List, Tuple

# Polynomial in Z[q]: tuple of ints, index = exponent of q, no trailing zeros
Poly = Tuple[int, ...]


def p_trim(a: List[int]) -> Poly:
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def p_add(a: Poly, b: Poly, c: int = 1) -> Poly:
    if c == 0 or not b:
        return a
    n = max(len(a), len(b))
    out = [0] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += c * x
    return p_trim(out)


def p_mul_q(a: Poly, shift: int = 1) -> Poly:
    if not a:
        return ()
    return (0,) * shift + a


def p_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return p_trim(out)


def p_is_nonneg(a: Poly) -> bool:
    return all(x >= 0 for x in a)


def p_str(a: Poly) -> str:
    if not a:
        return "0"
    terms = []
    for e, c in enumerate(a):
        if c == 0:
            continue
        sgn = "+" if c > 0 else "-"
        ac = abs(c)
        if e == 0:
            t = f"{ac}"
        elif e == 1:
            t = "q" if ac == 1 else f"{ac}q"
        else:
            t = f"q^{e}" if ac == 1 else f"{ac}q^{e}"
        if not terms:
            terms.append(t if c > 0 else f"-{t}")
        else:
            terms.append(f" {sgn} {t}")
    return "".join(terms)


# 5 partitions of {a, s, t}:
# 0: a|s|t  (3 blocks)
# 1: st|a   (2 blocks)
# 2: as|t   (2 blocks)
# 3: at|s   (2 blocks)
# 4: ast    (1 block)
PART_BLOCKS = [3, 2, 2, 2, 1]
PART_NAMES = ["a|s|t", "st|a", "as|t", "at|s", "ast"]

# 15 unordered pairs (i <= j)
PAIRS = [(i, j) for i in range(5) for j in range(i, 5)]
PAIR_IDX = {p: k for k, p in enumerate(PAIRS)}


def canon_pair(i: int, j: int) -> Tuple[int, int]:
    return (i, j) if i <= j else (j, i)


def apply_join(p: int, u: str, v: str) -> int:
    # Return partition index after merging u and v in partition p
    # Partition maps: {a, s, t} -> component id
    maps = [
        {"a": 0, "s": 1, "t": 2},
        {"a": 0, "s": 1, "t": 1},
        {"a": 0, "s": 0, "t": 1},
        {"a": 0, "s": 1, "t": 0},
        {"a": 0, "s": 0, "t": 0},
    ]
    m = dict(maps[p])
    cu, cv = m[u], m[v]
    if cu != cv:
        hi, lo = max(cu, cv), min(cu, cv)
        for k in m:
            if m[k] == hi:
                m[k] = lo
    # Classify
    sa = m["a"] == m["s"]
    at = m["a"] == m["t"]
    st = m["s"] == m["t"]
    if sa and at:
        return 4
    if st:
        return 1
    if sa:
        return 2
    if at:
        return 3
    return 0


def build_op_P() -> List[List[Tuple[int, int, int]]]:
    """
    Parallel add edge (s, t).
    For each input unordered pair (r, b), we add:
      - edge in R: (join(r,s,t), b), delta_e = delta_k - delta_nc = 0 - 0 = 0!
        Wait: check e_R = k_R - n_c(r). Adding an edge inside graph merges 2 comps iff s,t disconnected in r,
        which decreases BOTH k_R and n_c(r) by 1! So e_R is unchanged!
      - edge in B: (r, join(b,s,t)), delta_e = 0!
    Wait: for symmetric unordered pair (r, b) with r < b, we sum over BOTH orientations (r,b) and (b,r) divided by 2,
    which means we track the symmetrized vector v_{(r,b)} = sum_{ordered (R,B) with color set {r,b} -> wait!
    Let's check TRACK_B_SP_BREAKTHROUGH.md: v_{(r,b)} for r<b is COUNT of ordered pairs (R,B) with type (r,b)!
    Since by R<->B symmetry, count(r,b) == count(b,r), for each ordered state (r,b) we just apply edge-in-R and edge-in-B!
    """
    # Return adj[dst_idx] = list of (src_idx, q_shift, coeff)
    adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(15)]
    for dst_k, (dr, db) in enumerate(PAIRS):
        terms: Dict[Tuple[int, int], int] = {}
        for src_k, (sr, sb) in enumerate(PAIRS):
            # Take representative ordered input (sr, sb).
            # Edge in R: (join(sr, s, t), sb)
            # Edge in B: (sr, join(sb, s, t))
            for (nr, nb) in [(apply_join(sr, "s", "t"), sb), (sr, apply_join(sb, "s", "t"))]:
                if (nr, nb) == (dr, db):
                    terms[(src_k, 0)] = terms.get((src_k, 0), 0) + 1
            # If sr != sb, also ordered input (sb, sr) has same count v_{(sr,sb)}!
            if sr != sb:
                for (nr, nb) in [(apply_join(sb, "s", "t"), sr), (sb, apply_join(sr, "s", "t"))]:
                    if (nr, nb) == (dr, db):
                        terms[(src_k, 0)] = terms.get((src_k, 0), 0) + 1
        adj[dst_k] = [(sk, qs, c) for (sk, qs), c in sorted(terms.items())]
    return adj


def build_op_extend(side: str) -> List[List[Tuple[int, int, int]]]:
    """
    Series extension: attach new vertex s' with edge (s', s) (side='s') or t' with (t', t) (side='t').
    For an ordered pair (R, B) of type (sr, sb):
      Adding new isolated vertex s' increases k_R by 1 and k_B by 1.
      Then edge (s', s) goes in R (merges s' with s in R, so k_R unchanged, s' inherits s's block, k_B increased by 1!)
      or edge (s', s) goes in B (k_R increased by 1, s' becomes singleton in R; k_B unchanged, s' inherits s's block in B).
      Forget old s, rename s' -> s!
    Let's compute new partition and delta_e = delta(k_R - n_c(r)) + delta(k_B - n_c(b)).
    """
    other = "t" if side == "s" else "s"
    maps = [
        {"a": 0, "s": 1, "t": 2},
        {"a": 0, "s": 1, "t": 1},
        {"a": 0, "s": 0, "t": 1},
        {"a": 0, "s": 1, "t": 0},
        {"a": 0, "s": 0, "t": 0},
    ]

    def forget_side(p: int) -> Tuple[int, int]:
        # Make `side` a singleton (remove old `side`, keep {a, other})
        m = maps[p]
        same = m["a"] == m[other]
        if same:
            # {a, other} | side
            np = 3 if side == "s" else 2
        else:
            # a | other | side
            np = 0
        # delta(k - n_c): k increased by 1, n_c(new) - n_c(old)
        # Wait: delta_e = delta_k - (n_c(np) - n_c(p)) = 1 - (PART_BLOCKS[np] - PART_BLOCKS[p])
        de = 1 - (PART_BLOCKS[np] - PART_BLOCKS[p])
        return np, de

    def keep_side(p: int) -> Tuple[int, int]:
        # s' inherits s's component, so partition unchanged, k unchanged -> de = 0
        return p, 0

    adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(15)]
    for dst_k, (dr, db) in enumerate(PAIRS):
        terms: Dict[Tuple[int, int], int] = {}
        for src_k, (sr, sb) in enumerate(PAIRS):
            oris = [(sr, sb)] if sr == sb else [(sr, sb), (sb, sr)]
            for (or_, ob) in oris:
                # edge in R: keep R, forget B
                nr, er = keep_side(or_)
                nb, eb = forget_side(ob)
                if (nr, nb) == (dr, db):
                    terms[(src_k, er + eb)] = terms.get((src_k, er + eb), 0) + 1
                # edge in B: forget R, keep B
                nr, er = forget_side(or_)
                nb, eb = keep_side(ob)
                if (nr, nb) == (dr, db):
                    terms[(src_k, er + eb)] = terms.get((src_k, er + eb), 0) + 1
        adj[dst_k] = [(sk, qs, c) for (sk, qs), c in sorted(terms.items())]
    return adj


def apply_op(adj, v: List[Poly]) -> List[Poly]:
    out: List[Poly] = [()] * 15
    for dst, terms in enumerate(adj):
        acc: Poly = ()
        for sk, qs, c in terms:
            if v[sk]:
                acc = p_add(acc, p_mul_q(v[sk], qs), c)
        out[dst] = acc
    return out


def brute_force_1term(edges: List[Tuple[str, str]]) -> List[Poly]:
    """
    Enumerate all 2^m 2-colorings of graph with vertices {'a','s','t', 'v0', ...}.
    """
    verts = sorted({u for e in edges for u in e})
    vi = {x: i for i, x in enumerate(verts)}
    n = len(verts)
    m = len(edges)
    out = [{} for _ in range(15)]

    def part_of(mask: int) -> int:
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        k = n
        for i in range(m):
            if (mask >> i) & 1:
                ru, rv = find(vi[edges[i][0]]), find(vi[edges[i][1]])
                if ru != rv:
                    par[ru] = rv
                    k -= 1
        ra, rs, rt = find(vi["a"]), find(vi["s"]), find(vi["t"])
        sa, at, st = ra == rs, ra == rt, rs == rt
        if sa and at:
            p = 4
        elif st:
            p = 1
        elif sa:
            p = 2
        elif at:
            p = 3
        else:
            p = 0
        return p, k - PART_BLOCKS[p]

    full = (1 << m) - 1
    for rmask in range(1 << m):
        pr, er = part_of(rmask)
        pb, eb = part_of(full ^ rmask)
        if pr <= pb:
            k = PAIR_IDX[(pr, pb)]
            e = er + eb
            out[k][e] = out[k].get(e, 0) + 1
    res = []
    for d in out:
        if not d:
            res.append(())
        else:
            mx = max(d)
            res.append(p_trim([d.get(i, 0) for i in range(mx + 1)]))
    return res


def base_v0() -> List[Poly]:
    # s-a-t: R={as,t}, B={at,s} -> (2,3) count=1; R={ast}, B={a|s|t} -> (0,4) count=1
    v = [()] * 15
    v[PAIR_IDX[(0, 4)]] = (1,)
    v[PAIR_IDX[(2, 3)]] = (1,)
    return v


def print_op(name: str, adj):
    print(f"=== Operator {name} ===")
    for dst, terms in enumerate(adj):
        if not terms:
            continue
        rhs = []
        for sk, qs, c in terms:
            qpart = "" if qs == 0 else ("q" if qs == 1 else f"q^{qs}")
            cpart = "" if (c == 1 and qpart) else str(c)
            rhs.append(f"{cpart}{qpart}*{PAIRS[sk]}")
        print(f"  {PAIRS[dst]}' = " + " + ".join(rhs))


def main():
    MP = build_op_P()
    ML = build_op_extend("s")
    MR = build_op_extend("t")
    print_op("M_P", MP)
    print_op("M_L", ML)
    print_op("M_R", MR)

    # Cross-check with brute force!
    v0 = base_v0()
    bf0 = brute_force_1term([("s", "a"), ("a", "t")])
    assert v0 == bf0, f"v0 mismatch: {v0} vs {bf0}"

    # P: add (s,t)
    assert apply_op(MP, v0) == brute_force_1term([("s", "a"), ("a", "t"), ("s", "t")])
    # L: s - s1 - a - t
    assert apply_op(ML, v0) == brute_force_1term([("s", "s1"), ("s1", "a"), ("a", "t")])
    # R: s - a - t1 - t
    assert apply_op(MR, v0) == brute_force_1term([("s", "a"), ("a", "t1"), ("t1", "t")])
    # P L R P
    v_test = apply_op(MP, apply_op(MR, apply_op(ML, apply_op(MP, v0))))
    bf_test = brute_force_1term([
        ("s", "s1"), ("s1", "a"), ("a", "t1"), ("t1", "t"), ("s1", "t1"), ("s", "t")
    ])
    assert v_test == bf_test, f"PLRP mismatch!\n{v_test}\nvs\n{bf_test}"
    print("\n[PASS] Exact brute-force cross-check of v0, M_P, M_L, M_R, and P*L*R*P!")

    # Verify P(LR)^k P identity!
    print("\n=== Checking P(LR)^k P ===")
    for k in range(1, 5):
        v = apply_op(MP, v0)
        for _ in range(k):
            v = apply_op(ML, v)
            v = apply_op(MR, v)
        v = apply_op(MP, v)
        d04_12_13 = p_add(p_add(v[PAIR_IDX[(0,4)]], v[PAIR_IDX[(1,2)]], -1), v[PAIR_IDX[(1,3)]], -1)
        s24_34 = p_add(v[PAIR_IDX[(2,4)]], v[PAIR_IDX[(3,4)]], 1)
        print(f"k={k}: v(0,4)={p_str(v[PAIR_IDX[(0,4)]])}, v(1,2)+v(1,3)={p_str(p_add(v[PAIR_IDX[(1,2)]], v[PAIR_IDX[(1,3)]]))}, "
              f"diff={p_str(d04_12_13)}, v(2,4)+v(3,4)={p_str(s24_34)}")
        print(f"     v(2,3)={p_str(v[PAIR_IDX[(2,3)]])}, v(0,1)={p_str(v[PAIR_IDX[(0,1)]])}, v(1,1)={p_str(v[PAIR_IDX[(1,1)]])}, v(1,4)={p_str(v[PAIR_IDX[(1,4)]])}, v(4,4)={p_str(v[PAIR_IDX[(4,4)]])}")
        print(f"     v(0,0)={p_str(v[PAIR_IDX[(0,0)]])}, v(0,2)={p_str(v[PAIR_IDX[(0,2)]])}, v(0,3)={p_str(v[PAIR_IDX[(0,3)]])}, v(2,2)={p_str(v[PAIR_IDX[(2,2)]])}, v(3,3)={p_str(v[PAIR_IDX[(3,3)]])}")

    #WAIT! Check ALL 15 coordinates of M_P, M_L, M_R on a random word, AND notice degrees / q-homogeneity!
    print("\n=== Checking degree structure of v for word PLRPP ===")
    v = v0
    for ch, op in [("P", MP), ("L", ML), ("R", MR), ("P", MP)]:
        v = apply_op(op, v)
    for idx, p in enumerate(PAIRS):
        print(f"  {p} (blocks={PART_BLOCKS[p[0]]+PART_BLOCKS[p[1]]}): {p_str(v[idx])}")


if __name__ == "__main__":
    main()