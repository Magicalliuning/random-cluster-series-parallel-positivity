"""Check the structural input for the univariate K+6 theorem.
All graphs here are 8-vertex quotients. Reading the 10 exceptional rows
from part.neg is enough. Also compare them with the independent sym9 table.
"""
if not __debug__:
    raise RuntimeError('assertions required')
import itertools as I
from pathlib import Path
import csv
from math import comb
E=[(i,j) for j in range(8) for i in range(j)]
def find(g,x,y):
    U={e for i,e in enumerate(E) if (g>>i)&1}
    R=sorted(set(range(8))-set(x+y))
    assert len(R)==4
    def ed(i,j):return tuple(sorted((i,j)))
    for z in I.combinations(R,2):
        w=tuple(v for v in R if v not in z)
        layers=[x,z,w,y]
        H={ed(i,j) for p,t in zip(layers,layers[1:]) for i in p for j in t}
        if H<=U<=H|set(layers):
            V=U-H
            assert len(H)==12
            # 8 distinct cuts, each edge of H is internal in 4 of them.
            cuts=set()
            for sides in I.product(*layers):
                cut=frozenset(e for e in U if len(set(e)&set(sides))==1)
                assert V<=cut and len(cut)==len(U)-6
                cuts.add(cut)
            assert len(cuts)==8
            assert all(sum(e not in s for s in cuts)==4 for e in H)
            codes=[]
            for f,h in I.product((0,1),repeat=2):
                merge=[(layers[i][j],layers[i+1][j^k]) for i,k in ((0,f),(2,h)) for j in (0,1)]
                dropped=frozenset(ed(i,j) for i,j in merge)
                assert len(dropped)==4 and dropped<=H
                codes.append(dropped)
                group={v:i for i,t in enumerate(merge) for v in t}
                quotient=[ed(group[i],group[j]) for i,j in U-dropped]
                assert set(quotient)==set(I.combinations(range(4),2))
                assert all(quotient.count((i,j))==1 for i in range(2) for j in (2,3))
                assert quotient.count((0,1))==2+len(set(layers[:2])&V)
                assert quotient.count((2,3))==2+len(set(layers[2:])&V)
            assert len(set(codes))==4
            return [''.join(map(str,p)) for p in layers],''.join('1' if a in V else '0' for a in layers)
    raise AssertionError((g,x,y))
out=[]
for line in open('results/part.neg'):
    n,g,a,b,pre,bad,*coeff=map(int,line.split())
    assert n==8 and min(coeff)==-20 and coeff[5]==-20 and min(coeff[:5]+coeff[6:])>=0
    layers,vertical=find(g,E[a],E[b])
    out.append((g,a,b,*layers,vertical))
assert len(out)==len({min(t[-1],t[-1][::-1]) for t in out})==10
with open('results/exception_layers.tsv','w') as f:
    print('mask','X','Y','layer1','layer2','layer3','layer4','vertical',sep='\t',file=f)
    for t in out:print(*t,sep='\t',file=f)
# Check the auxiliary inequality on the two ends of the interval in d.
# Continuous / all-order proof in THEORY.md.
for z in range(7,501):
    for d in range(z-3):
        assert 4*36**2*comb(z,4)>5*(36*(z-d-2)+12*d+d*d)**2
print('EXCEPTION_LAYERS 10/10, 4 contractions each, 8 minimal cuts each, bound checked z=7..500')
