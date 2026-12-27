"""Exact constant and structural tests for the rank-five lemma in NUCLEUS.md."""
from fractions import Fraction as F
from math import factorial,comb
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise RuntimeError('assertions required')
def arithmetic():
    ratio=F(42,121)**297*F(1331,100)**180/2**220
    assert ratio<F(1,2)
    assert sum(F(160,99)**j/factorial(j) for j in range(11))>5
    g=65536;e=(99*g+39)//40
    assert F(42,121)*(1+F(1,e+1))**20<F(1,2)
    assert F(4*9**5*(3*g)**20,1<<(g//120))*F(11,10)**3<F(1,2)
    assert 20*120*2<g
    assert F(1,2)*2+F(1,3)+2*F(1,4)==F(11,6)
    for n,m in ((4,5),(6,8),(8,11)):
        q,s=divmod(2*m,n)
        if n==4:assert m>n*n//4
        else:assert (n-s)*comb(q,2)+s*comb(q+1,2)>comb(n,2)-m
    print('ROOT_ARITHMETIC 120th power < 1/2, g>=65536, bounds checked',flush=True)
def incident(E):
    A={}
    for a,b in E:
        A.setdefault(a,set()).add(b);A.setdefault(b,set()).add(a)
    return A
def edge(u,v):return (u,v) if u<v else (v,u)
def reachable(root,A):
    seen={root};q=[root]
    for v in q:
        for x in A.get(v,()):
            if x not in seen:
                seen.add(x);q.append(x)
    return seen
def prune(E,a):
    E=set(E);A=incident(E)
    while True:
        v=next((u for u in A if u!=a and len(A[u])==1),None)
        if v is None:return E
        w=next(iter(A[v]));E.remove(edge(v,w));A[w].remove(v);del A[v]
def step(E,a,i,g):
    A=incident(E)
    assert len(E)-len(A)+1==i and len(reachable(a,A))==len(A)
    assert all(2<=len(y)<=3 for x,y in A.items() if x!=a)
    if i==1:
        core=prune(E,-1)
        assert len(core)>=g and all(len(v)==2 for v in incident(core).values())
        assert not prune(E-core,a)
        return set(),len(core)
    d=[0,1,2,3,4,4][i];opts=[]
    for b in A:
        if len(A[b])!=3:continue
        for c in A[b]:
            q=[b,c];P={edge(b,c)}
            while len(A[q[-1]])==2 and q[-1]!=a:
                x=next(iter(A[q[-1]]-{q[-2]}))
                P.add(edge(q[-1],x));q.append(x)
            if len(A[q[-1]])<3 or len(P)*d<g:continue
            H=E-P
            if not H or len(reachable(a,incident(H)))!=len(incident(H)):continue
            H=prune(H,a)
            if len(H)-len(incident(H))+1!=i-1:continue
            if E-H-P:
                M=incident(E-H-P)
                assert max(map(len,M.values()))<=2 and len(M)==len(E-H-P)+1
                assert len(reachable(next(iter(M)),M))==len(M)
            opts.append((H,len(P)))
    assert opts,(i,E,a,g)
    return max(opts,key=lambda item:item[1])
def test(name,n,E,g):
    # Every connected (n+4)-edge spanning subgraph, each possible root.
    seen=set();loops=Counter();spanning=0
    for arr in combinations(E,n+4):
        A=incident(arr)
        if len(reachable(0,A))!=n:continue
        spanning+=1
        for a in range(n):
            f=prune(arr,a);key=a,frozenset(f)
            if key in seen:continue
            seen.add(key);saved=0
            for i in range(5,0,-1):
                h,L=step(f,a,i,g)
                loops[i]+=int(len(f)-len(h)>L)
                saved+=min(g//2-1,L)
                f=h
            assert not f and saved*6>=11*g-12
    assert spanning>0
    print('ROOT_GEOMETRY',name,spanning,'spanning',len(seen),'rooted cores, tails',sorted(loops.items()),flush=True)
def kraft(name,n,E,g):
    # Verify the first-return length sum on each tree that is a simple path.
    A=incident(E);seen=set();c=0
    def extend(u,path):
        U=set(path);r=frozenset(edge(x,y) for x,y in zip(path,path[1:]))
        if r in seen:return
        seen.add(r)
        if r:
            def walk(z,V):
                total=F(0)
                for v in A[z]-V:
                    if v in U:total+=F(1,2)
                    else:total+=walk(v,V|{v})/2
                return total
            val=F(0)
            for v in U:
                for w in A[v]:
                    if edge(v,w) in r:continue
                    val+=1 if w in U else walk(w,{v,w})
            assert val<=len(r)+3
        if len(path)<=g:
            for w in A[u]-U:extend(w,path+[w])
    # Separate path starts to allow the empty path at each vertex.
    total=0
    for u in range(n):
        seen=set();extend(u,[u]);total+=len(seen)-1
    print('FIRST_RETURN',name,total,'oriented paths',flush=True)
arithmetic()
cube=[(u,u^k) for u in range(8) for k in (1,2,4) if u<(u^k)]
# g=4 is below the analytic root theorem. Use girth-six Heawood for the full test.
H=json.loads(Path('data/Heawood.json').read_text())
E=list(map(tuple,H['edges']))
test('Heawood',14,E,6)
kraft('cube',8,cube,4)
kraft('Heawood',14,E,6)
