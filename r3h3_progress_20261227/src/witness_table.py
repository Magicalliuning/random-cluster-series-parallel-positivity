"""Exact floor/ceiling tables for WITNESSES.md. No floating point."""
from fractions import Fraction as F
from pathlib import Path
from readlaw import grid
from functools import lru_cache
S=1<<56;A=18;K=14;D=9
lower=lambda v:(v.numerator*S)//v.denominator
upper=lambda v:-lower(-v)
def terms():
    for k,(q,t) in enumerate(grid()):
        if t<F(1,2):continue
        z=t*q
        def W(s):return ((1+z)**s-1)/z if z else F(s)
        r=z/(1+z);h=t*(1+z)**2/(1+t*W(3))
        assert 0<=r<=h<=1
        C=[F(0)]+[(1+t)/(1+t*W(j)) for j in range(1,K+1)]
        a=[1-(t/(1+t))**j for j in range(D+1)]
        if 2*C[3]<=(1+t)*a[1]*a[1]:continue
        vals=[k]
        for i in range(A+1):
            for j in range(A+1-i):
                p=h**i*r**j
                vals.extend([lower(p),S-upper(p)])
        vals.extend(lower(v) for v in C)
        vals.extend(upper((1+t)*v*w) for v in a for w in a)
        assert min(vals)>=0 and max(vals)<1<<64
        yield vals
if __name__=='__main__':
    rows=list(terms());out=Path('data/witness_points.txt')
    with out.open('w') as f:
        print(S,A,K,D,len(rows),file=f)
        for row in rows:print(*row,file=f)
    print('WITNESS_GRID',len(rows),'rows width',len(rows[0]),'unit',S)
