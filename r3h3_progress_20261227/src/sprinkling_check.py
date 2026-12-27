"""Auxiliary finite checks for SPRINKLING.md. No floating arithmetic."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
def numerical():
    assert F(1280*64*22,2**25)<F(1,16)
    assert F(15,16)**2*(F(15,16)**2-F(1,15))-F(1,8)>F(1,2)
    checked=0
    for g in range(64,4098,2):
        p=F(1,64*g)
        assert 16*g*g<=2**(g//4) if g%4==0 else (16*g*g)**2<=2**(g//2)
        assert (8*p)**3+F(1,16*g*g)<=F(1,8*g*g)
        assert 2*(16*p+F(1,16*g*g))<=F(1,g)
        assert 576*g*p*p<=F(1,4*g)
        assert 4+F(3,2)+1+F(36,64)+F(1,4)<=10
        assert F(8,3)+F(3,2*g)+F(516,64*g)<=10
        assert F(20,g)<F(1,2)
        for b,c in ((F(1,4),1/(8*p)),(F(1,8),1/(16*p)),(F(1,4*g),2)):
            assert p*c<=b/2 and c>=2
        assert 3+F(g-1,4)<=F(g,2) and F(g,4)>=1+F(g-1,8)
        # Compare old and new sufficient conditions by an integer log2 overestimate.
        assert 2**25*(2+F((g-1).bit_length(),14))<2**17*g*g
        # h=2^w lets us compare all logarithmic inequalities as fractions:
        # replace log2(g) by the next larger integral value on both sides.
        for w in (0,1,3,7,13,23,47,100,1000):
            h=1<<w;M=g*h;G=(g-1).bit_length()
            lam=2+F(G,14+w)
            for K in (1,g,20*M):
                cap=M+K*lam;s=-(-cap.numerator//cap.denominator)
                assert s+M<=22*M*lam
                assert (14+w)*(s+1)>(25+G+w)*K
                assert F(1280*64*(s+M),2**25*M)/lam<F(1,16)
                checked+=1
    print('SPRINKLE_ARITHMETIC',checked,'rational tests, base g=64 to 4096',flush=True)
def partition(n,E):
    r=list(range(n))
    for a,b in E:
        x,y=r[a],r[b]
        if x!=y:
            r=[x if z==y else z for z in r]
    return tuple(r)
def small(name,n,E):
    # Isolate the actual thinning / restoring comparison (no girth claims
    # for these controls). Choose endpoints of S as well as up to four roots.
    p0=F(1,3);p=F(1,7);q=p/p0
    checks=0;states=0
    for r in range(3):
        for S in combinations(E,r):
            H=[e for e in E if e not in S]
            g=partition(n,H)
            marks=sorted(set([0,1,n-1,n-2]+[v for e in S for v in e]))
            Fused=[]
            for e in H:
                c=partition(n,Fused)
                if c[e[0]]!=c[e[1]]:Fused.append(e)
            live={v for e in Fused for v in e}
            edges=len(H)
            total=exact=lower=mean=F(0)
            # For testing, thinning the quotient uses a spanning tree
            # on each component of the fixed spanning forest.
            for a in range(1<<edges):
                part=partition(n,[e for j,e in enumerate(H) if a>>j&1])
                split={x for x in set(g) if len({part[i] for i in range(n) if g[i]==x})>1}
                N=len({part[v] for v in live if g[v] in split})
                num=len(set(part))-len(set(g))
                assert 0<=num<=N
                success=all(g[x]!=g[y] or part[x]==part[y] for x,y in combinations(marks,2))
                u=a.bit_count();v=edges-u
                weight=p0**v*(1-p0)**u
                total+=weight;mean+=N*weight
                lower+=weight*(1-q)**N
                exact+=int(success)*p**v*(1-p)**u
                states+=1
            assert total==1 and exact>=lower>=1-mean*q
            checks+=1
    print('TWO_STAGE_CONTROL',name,'deleted choices',checks,'edge configurations',states,flush=True)
numerical()
small('K33',6,[(i,j) for i in range(3) for j in range(3,6)])
small('cube',8,[(i,i^k) for i in range(8) for k in [1,2,4] if i<(i^k)])
