"""All arithmetic here is exact.  The 2-forest lower bound uses disjoint
paths plus the signed all-minors identity.  Crossover uses one arm pair per
orientation, since two different paths need not be incompatible off forests."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import groupby
from math import gcd
from functools import lru_cache
from pathlib import Path
import json, sys, time

def lap(adj):
    # Bareiss fraction-free Gauss-Jordan on a positive definite minor.
    n=len(adj);m=n-1
    A=[[len(adj[i]) if i==j else -int(j in adj[i]) for j in range(m)] for i in range(m)]
    for i,row in enumerate(A):row+= [int(i==j) for j in range(m)]
    d=1
    for k in range(m):
        piv=A[k];u=piv[k];assert u>0
        for i,row in enumerate(A):
            if i==k:continue
            a=row[k]
            for j in range(k+1,m*2):row[j]=(u*row[j]-a*piv[j])//d
        d=u
    G=[row[m:]+[0] for row in A]+[[0]*n]
    for i in range(n):
        for j in range(n):
            assert G[i][j]==G[j][i]
            if i<m:assert len(adj[i])*G[i][j]-sum(G[x][j] for x in adj[i])==d*int(i==j)
    div=gcd(d,*(x for row in G for x in row))
    return d,div,d//div,[[x//div for x in row] for row in G]

def det(A):
    # Only small SPD principal-potential matrices, no pivoting needed.
    n=len(A);d=1
    for k in range(n-1):
        r=A[k];v=r[k]
        assert v>0
        for i in range(k+1,n):
            a=A[i];s=r[i]
            for j in range(i,n):a[j]=(a[j]*v-s*r[j])//d
        d=v
    assert A[-1][-1]>0
    return A[-1][-1]

def run(name):
    start=time.process_time()
    file=Path('results')/name;g=json.loads(Path('data/'+name+'.json').read_text())
    n=g['n'];adj=[set() for _ in range(n)]
    for u,v in g['edges']:adj[u].add(v);adj[v].add(u)
    tau,div,den,G=lap(adj)
    @lru_cache(maxsize=120000)
    def minor(R):
        V=[]
        while R:
            V.append((R&-R).bit_length()-1);R&=R-1
        assert len(V)>=4
        t=V.pop()
        A=[[G[i][j]+G[t][t]-G[t][j]-G[i][t] for j in V] for i in V]
        x,y=divmod(tau*det(A),den**len(V))
        assert not y and x>0
        return x
    known={}
    if n<=36:
        for l in list(open(file.with_suffix('.cert')))[1:]:
            v=list(map(int,l.split()[:13]));assert v[11]==tau
            known[3*v[0]+v[1]]=v[12]
    groups=groupby((tuple(map(int,s.split())) for s in open(file.with_suffix('.arms'))),lambda x:x[0])
    lows=[tuple(map(int,s.split())) for s in open(file.with_suffix('.low'))]
    forests=[tuple(map(int,s.split())) for s in open(file.with_suffix('.forest'))]
    total=0;minimum=None;worst=None;raw=None;na=0
    with file.with_suffix('.minors').open('w') as out:
        for rid,rows in groups:
            assert rid==total;total+=1
            a,b,c,d,mult,D,L,T,*_=lows[rid]
            assert forests[rid][:5]==(a,b,c,d,mult)
            ways=[0,0];ops=[set(),set()]
            for _,p,u,v,w,z in rows:
                P=(u<<64)|v;Q=(w<<64)|z
                assert not P&Q and P>>a&1 and Q>>b&1 and P>>(d if p else c)&1 and Q>>(c if p else d)&1
                s=P.bit_count()-1;t=Q.bit_count()-1
                assert s+t<=L+1
                ops[p].add((s+t,min(s,t)+3));ways[p]+=minor(P|Q);na+=1
            # Positive if the ac|bd orientation wins, negative for ad|bc.
            delta=div*(G[a][c]-G[a][d]-G[b][c]+G[b][d])
            bound=max(2*ways[0]-delta,2*ways[1]+delta)
            assert bound>=sum(ways)>0
            if known:
                f=known[rid]
                assert f>=bound and not (f+delta)%2
                v=F(bound,f)
                worst=v if worst is None else min(v,worst)
            w=F(bound,tau)
            v=F(forests[rid][8],forests[rid][9])
            raw=v if raw is None else min(v,raw)
            minimum=w if minimum is None else min(w,minimum)
            # Pareto minimal pairs can be regenerated from E and p.
            def par(S):
                return ','.join(f'{e}.{p}' for e,p in sorted(S)
                    if all(a>e or b>p or (a,b)==(e,p) for a,b in S)) or '-'
            print(a,b,c,d,mult,tau,ways[0],ways[1],delta,bound,par(ops[0]),par(ops[1]),file=out)
    assert total==len(lows)==len(forests) and (not known or total==len(known))
    print(name,'tau',tau,'scale',den,'rows',total,'arms',na,'min_f2/tau',minimum,'old',raw,'min_recovered',worst,'cache',minor.cache_info(),'cpu',round(time.process_time()-start,3),flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:run(a)
