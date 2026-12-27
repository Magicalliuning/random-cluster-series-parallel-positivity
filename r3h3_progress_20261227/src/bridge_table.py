"""Independently validate edge transitivity, then make the improved penalty table."""
from fractions import Fraction as F
from pathlib import Path
import json
from readlaw import grid
from witness_table import S,A,K,D,lower,upper
names=['Heawood','TutteCoxeter','Gray','Foster','Tutte12Cage']
rho=F(125,189)
def validate(name):
    g=json.loads(Path(f'data/{name}.json').read_text())
    n=g['n'];E=set(tuple(sorted(e)) for e in g['edges']);m=len(E);x,y=min(E)
    assert n<=126 and F(n-1,m)<=rho and 2*m==3*n
    orb=set()
    for s in open(f'data/{name}.aut'):
        a=list(map(int,s.split()));v=tuple(sorted((a[x],a[y])))
        if v in orb:continue
        assert sorted(a)==list(range(n)) and {tuple(sorted((a[i],a[j]))) for i,j in E}==E
        orb.add(v)
        if len(orb)==m:break
    assert orb==E
    print('EDGE_TRANSITIVE',name,m,F(n-1,m),flush=True)
def terms():
    for k,(q,t) in enumerate(grid()):
        if t<F(1,2):continue
        z=t*q
        def W(s):return ((1+z)**s-1)/z if z else F(s)
        r=z/(1+z);h=t*(1+z)**2/(1+t*W(3))
        assert 0<=r<=h<=1
        C=[F(0)]+[(1+t)/(1+t*W(j)) for j in range(1,K+1)]
        a=[min(1-(t/(1+t))**j,j*rho/t) for j in range(D+1)]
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
    assert __debug__
    for n in names:validate(n)
    rows=list(terms())
    with open('data/bridge_points.txt','w') as f:
        print(S,A,K,D,len(rows),file=f)
        for r in rows:print(*r,file=f)
    print('BRIDGE_GRID',len(rows),flush=True)
