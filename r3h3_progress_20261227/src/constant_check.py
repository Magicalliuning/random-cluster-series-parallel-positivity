"""Finite arithmetic and structural regression for CONSTANT.md."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations
if not __debug__:raise RuntimeError('assertions required')
def arith():
    assert Q(1280*64*163,2**28)<Q(1,16)
    assert 8*14>=25+84 and 81-112*Q(7,8)<-1
    assert 2*63**16>=64**16
    assert 2*(2**64-1)**8>2**512
    a=Q(9,2**16)
    assert a/(1-a)<Q(1,2)
    assert 2**3*256**(3*8)>(258)**(3*8) # growth per g += 2
    for g in range(256,4098,2):
        r=1<<(g//4)
        assert 4*g*g<=r
        assert 2*(g<<(g//2))*9**g*32<32**g*23
        assert 2**(3*g)>=(24*g**3)**16
        assert r**16>=(12*g**3)**16*2**g
        assert g<<(g//2)<=2**g
        assert 4*g+3*g+6<=8*g
    print('CONSTANT_ARITHMETIC 1921 even g from 256 to 4096',flush=True)
def parts(n,E):
    p=list(range(n))
    for i,j in E:
        a=p[i];b=p[j]
        if a!=b:p=[a if t==b else t for t in p]
    return sorted(frozenset(v for v in range(n) if p[v]==j) for j in set(p))
def test():
    # All first-stage configurations on the cube. Run the geometric
    # construction at toy size r=2, so all nontrivial components are big.
    # Check assignment, disjoint paths and third-stage length without
    # relying on any numerical girth inequality.
    n=8;E=[(v,v^i) for v in range(n) for i in [1,2,4] if v<v^i]
    count=assigned=arcs=small=0
    for mask in range(1,1<<len(E)):
        components=parts(n,[e for j,e in enumerate(E) if mask>>j&1])
        big=[C for C in components if len(C)>=2];assert big
        own={v:i for i,C in enumerate(big) for v in C}
        regions=[C for C in parts(n,[e for e in E if all(v not in own for v in e)]) if C.isdisjoint(own)]
        R={v:i for i,C in enumerate(regions) for v in C}
        root=[];H=[];length=max([len(C)+1 for C in regions]+[1])
        for C in regions:
            adj=[i for j,v in enumerate(big) for i in [j] if any((u in C and w in v) or (w in C and u in v) for u,w in E)]
            assert adj
            root.append(min(adj))
            H.extend((min(adj),other) for other in adj[1:])
        for u,v in E:
            if u in own and v in own and own[u]!=own[v]:H.append((own[u],own[v]))
        assert len(parts(len(big),H))==1
        assert set(own)|set(R)==set(range(n))
        W={**own,**{v:root[i] for v,i in R.items()}}
        for j in range(1,(1<<len(big))-1):
            count+=1
            A={v for v,i in W.items() if (j>>i)&1}
            cross=[(a,b) for a,b in E if (a in A)!=(b in A)]
            touched=set();direct=0
            for a,b in cross:
                if a in R:touched.add(R[a]);assert b not in R
                elif b in R:touched.add(R[b])
                else:direct+=1
            assert 3*length*(len(touched)+direct)>=len(cross)>0
            arcs+=direct+len(touched)
        small+=len(regions);assigned+=1
    print('CONSTANT_GEOMETRY cube',assigned,'states',small,'regions',count,'group_choices',arcs,'disjoint_paths',flush=True)
arith()
test()
