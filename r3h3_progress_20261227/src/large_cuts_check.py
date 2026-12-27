"""Small finite regression tests of the size-filtered contraction proof.
Only rational and integer comparisons. The toy girths are not premises of
the large-girth theorem; directly check their small-set hypotheses."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,factorial
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
import json
def connected_sets(vertices):
    u=vertices
    while u:
        yield u
        u=(u-1)&vertices
def test(name,n,edges,s,b):
    assert n in (6,8,10,14)
    allv=(1<<n)-1;adj=[0]*n
    for u,v in edges:adj[u]|=1<<v;adj[v]|=1<<u
    assert all(x.bit_count()==3 for x in adj)
    @lru_cache(None)
    def neigh(mask):
        if not mask:return 0
        u=mask&-mask
        return neigh(mask-u)|adj[u.bit_length()-1]
    def connected(mask):
        v=mask&-mask
        while v:
            w=v|(neigh(v)&mask)
            if w==v:return v==mask
            v=w
    @lru_cache(None)
    def boundary(mask):
        return tuple((a,c) for a,c in edges if (mask>>a^mask>>c)&1)
    sides=[v for v in range(1,allv) if v&1 and min(v.bit_count(),n-v.bit_count())>=s]
    lam=min(len(boundary(v)) for v in sides)
    cuts=[v for v in sides if connected(v) and connected(allv^v)]
    assert cuts and all(len(boundary(v))>=2*b*v.bit_count() for v in range(1,allv) if v.bit_count()<s and connected(v))
    # Uniform priorities give an exactly uniform next eligible edge:
    # two already-large blocks can never become small again.
    dst={tuple(1<<i for i in range(n)):F(1)}
    terminal=defaultdict(F);visited=0
    while dst:
        nxt=defaultdict(F)
        for p,mass in dst.items():
            visited+=1;cross=Counter()
            for i,j in combinations(range(len(p)),2):
                if min(p[i].bit_count(),p[j].bit_count())>=s:continue
                c=sum(((p[i]>>a&1)*(p[j]>>z&1)+(p[i]>>z&1)*(p[j]>>a&1)) for a,z in edges)
                if c:
                    merged=tuple(sorted([t for l,t in enumerate(p) if l!=i and l!=j]+[p[i]|p[j]]))
                    cross[merged]+=c
            if not cross:
                assert min(v.bit_count() for v in p)>=s
                terminal[p]+=mass
            else:
                val=mass/sum(cross.values())
                for v,c in cross.items():nxt[v]+=val*c
        dst=nxt
    assert sum(terminal.values())==1
    observed=Counter();preserved=defaultdict(F);lowest=F(1)
    for v in cuts:
        k=len(boundary(v))
        prob=sum(val for p,val in terminal.items() if all(u&v in (0,u) for u in p))
        assert prob>0
        observed[k]+=1;preserved[k]+=prob
        lowest=min(lowest,prob)
    for k,p in preserved.items():
        assert k>=lam and p**lam<=(n//s)**(2*k)
    for p in terminal:
        assert len(p)<=n//s
        c=Counter()
        for i in range(1,1<<(len(p)-1)):
            v=sum(z for j,z in enumerate(p) if i>>j&1)
            c[len(boundary(v))]+=1
        for k,w in c.items():assert k>=lam and w**lam<=len(p)**(2*k)
    print('CONTRACTION',name,'s',s,'min_large_cut',lam,'partitions',visited,'final',len(terminal),
          'bonds',dict(sorted(observed.items())),'lowest_preserve',lowest,flush=True)
def bounds():
    cnt=0
    for g in range(64,4097,2):
        R=g//2-1;s=3<<(g//2-3)
        assert s>=max(2*g,g*g)
        assert 3**R>=g*g*2**R
        if g in (64,66,80,100,128,256,512,1024,2048,4096):
            assert (2*g-1)**R>=s*g**R
            assert 2*(4*g-1)**(2*g)>=(4*g)**(2*g)
            assert 2*(8*g-1)**(4*g)>=(8*g)**(4*g)
        cnt+=1
    print('GIRTH_INEQUALITIES',cnt,'first',64,'last',4096,flush=True)
    # Exact noninteger exponent test after raising to lambda.
    tests=0
    for n in range(2,51):
        for lam in range(2,13):
            for k in range(lam,4*lam+1):
                b,r=divmod(2*k,lam);h=b+1
                if n>=h:
                    pr=F(1)
                    for j in range(h+1,n+1):pr*=F(lam*j-2*k,lam*j)
                    assert pr**lam*n**(2*k)>=factorial(h)**lam
                    assert factorial(h)>=2**(h-1)
                else:assert 2**((n-1)*lam)<=n**(2*k)
                tests+=1
    print('KARGER_PRODUCT_CHECKS',tests,flush=True)
    with open('results/large_cuts.tsv','w') as out:
        print('g','lambda','q','t','epsilon','max_n','meets_min_order',sep='\t',file=out)
        for g in (64,80,128):
            s=3<<(g//2-3)
            for k in (2,4,6,8,g):
                for q,t in ((F(1,2),10**7),(F(1,10**6),10**12)):
                    eps=F(1,10**4)
                    assert ((1+q*t)/(128*g))**6*eps>=1
                    cap=s*((1+q*t)/(128*g))**(k//2)/10
                    m=int(cap)
                    assert m**4<=(s**4)*((1+q*t)/(128*g))**(2*k)*eps<(m+1)**4
                    print(g,k,q,t,eps,m,int(m>=2*((1<<(g//2))-1)),sep='\t',file=out)
if __name__=='__main__':
    bounds()
    test('K33',6,[(i,j) for i in range(3) for j in range(3,6)],3,F(1,2))
    test('Cube',8,[(i,i^j) for i in range(8) for j in (1,2,4) if i<(i^j)],3,F(1,2))
    test('Petersen',10,[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,5+i) for i in range(5)],4,F(1,2))
