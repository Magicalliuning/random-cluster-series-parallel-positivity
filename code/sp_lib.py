#!/usr/bin/env python3
"""Core exact Z[q] algebra and 1-terminal SP operator library."""
from __future__ import annotations
from typing import Dict, List, Tuple
from explore_sp import (
    Poly, PAIRS, PAIR_IDX, PART_BLOCKS, PART_NAMES,
    p_trim, p_add, p_mul_q, p_mul, p_is_nonneg, p_str,
    build_op_P, build_op_extend, apply_op, base_v0,
)


def dot_poly(ker: List[Poly], v: List[Poly]) -> Poly:
    acc: Poly = ()
    for k, x in zip(ker, v):
        if k and x:
            acc = p_add(acc, p_mul(k, x))
    return acc


def apply_transpose(adj, L_vec: List[Poly]) -> List[Poly]:
    res: List[Poly] = [()] * 15
    for dst, terms in enumerate(adj):
        ld = L_vec[dst]
        if not ld:
            continue
        for sk, qs, c in terms:
            res[sk] = p_add(res[sk], p_mul_q(ld, qs), c)
    return res


def glue_kernel_1term(g_out_edges: List[Tuple[str, str]], extra_verts: List[str], marks: Tuple[str, str, str, str]) -> List[Poly]:
    verts = sorted({"s", "t"} | set(extra_verts) | {u for e in g_out_edges for u in e})
    m_out = len(g_out_edges)
    part_edges = [
        [],
        [("s", "t")],
        [("a", "s")],
        [("a", "t")],
        [("a", "s"), ("a", "t")],
    ]
    all_verts = sorted(set(verts) | {"a"})
    avi = {x: i for i, x in enumerate(all_verts)}
    na = len(all_verts)

    def eval_union(edge_mask_out: int, p_k: int) -> Tuple[int, int, int]:
        par = list(range(na))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        k = na
        for i in range(m_out):
            if (edge_mask_out >> i) & 1:
                ru, rv = find(avi[g_out_edges[i][0]]), find(avi[g_out_edges[i][1]])
                if ru != rv:
                    par[ru] = rv
                    k -= 1
        for u, v in part_edges[p_k]:
            ru, rv = find(avi[u]), find(avi[v])
            if ru != rv:
                par[ru] = rv
                k -= 1
        ma, mb, mc, md = marks
        return k, (1 if find(avi[ma]) == find(avi[mb]) else 0), (1 if find(avi[mc]) == find(avi[md]) else 0)

    ker: List[Dict[int, int]] = [{} for _ in range(15)]
    full = (1 << m_out) - 1
    for idx, (pr, pb) in enumerate(PAIRS):
        for rmask in range(1 << m_out):
            kr, xr, yr = eval_union(rmask, pr)
            kb, xb, yb = eval_union(full ^ rmask, pb)
            if xr != xb and yr != yb:
                sgn = 1 if xr == yr else -1
                e = kr + kb
                ker[idx][e] = ker[idx].get(e, 0) + sgn
        if pr == pb:
            for e in list(ker[idx]):
                assert ker[idx][e] % 2 == 0
                ker[idx][e] //= 2

    res = []
    for d in ker:
        if not d:
            res.append(())
        else:
            mx = max(d)
            res.append(p_trim([d.get(i, 0) for i in range(mx + 1)]))
    return res