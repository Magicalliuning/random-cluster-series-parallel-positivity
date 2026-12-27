"""Upper witness for the forest minimum. Only exact integer and rational data."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import json,sys
from readlaw import quad,ratio,grid,laws
from nucleus_audit import dec
if not __debug__:raise RuntimeError("assertions required")
D=Path('data');R=Path('results')
sys.set_int_max_str_digits(100000)
def js(p):return json.loads(p.read_text())
def witness(name):
    g=js(D/f'{name}.json');n=g['n']
    adj=[[] for _ in range(n)]
    for u,v in g['edges']:adj[u].append(v);adj[v].append(u)
    assert all(len(V)==3 for V in adj)
    t=F(1,10000);rho=t/(1+t);p=1-(1+t)**-2;z=t*(1+t)*(2+t)
    assert 0<z<F(1,4) and 0<p<F(1,4)
    opts=[tuple(map(int,s.split())) for s in open(R/f'{name}.low2')]
    i,row=min(enumerate(opts),key=lambda w:(-w[1][5],w[1][6],w[1][8]))
    a,b,c,d,mu,L,T,T1,Tnext,U,coeff,raw=row
    reps=[tuple(map(int,s.split())) for s in open(D/f'{name}.reps')]
    assert quad(reps[i//3],i%3)==(a,b,c,d) and reps[i//3][4]==mu
    assert coeff==Tnext-L*T-T1-3*U and raw==coeff+2*g['m']*T
    def nb(u):
        # N_i(u,v) counts nonbacktracking walks. At i=2 exclude 3 reversals.
        f=[[int(u==v) for v in range(n)],[int(v in adj[u]) for v in range(n)]]
        for j in range(2,n):
            f.append([sum(f[-1][w] for w in adj[v])-(3 if j==2 else 2)*f[-2][v] for v in range(n)])
            assert min(f[-1])>=0 and sum(f[-1])==3*2**(j-1)
        return f
    A=nb(a);B=nb(b);arm=[0]*n
    for u,v in ((c,d),(d,c)):
        for h in range(1,n-2):
            if not A[h][u]:continue
            for j in range(1,n-1-h):
                arm[h+j]+=A[h][u]*B[j][v]*(1+min(h,j))
    counts=[0]*n
    for j in range(1,n):counts[j]=2*counts[j-1]+3*arm[j-1]
    assert counts[L]>=T and counts[L+1]>=Tnext
    counts[L]=T;counts[L+1]=Tnext
    # Independent chord check on all shortest trees. The connector is
    # necessarily a shortest path between its endpoints.
    def distances(x):
        r={x:0};Q=[x]
        for y in Q:
            for w in adj[y]:
                if w not in r:r[w]=r[y]+1;Q.append(w)
        return r
    dist=[distances(x) for x in range(n)]
    def paths(u,v,h,m=0):
        if (m>>u)&1 or dist[u][v]>h:return
        m|=1<<u
        if u==v:
            if h==0:yield m
            return
        for x in adj[u]:yield from paths(x,v,h-1,m)
    ch=Counter()
    for u,v in ((c,d),(d,c)):
        for h in range(dist[a][u],L-dist[b][v],2):
          for j in range(dist[b][v],L-h,2):
            k=L-h-j
            Q=list(paths(b,v,j))
            for s in paths(a,u,h):
              for r in Q:
                if r&s:continue
                for x in range(n):
                    if not s>>x&1:continue
                    for y in range(n):
                        if not r>>y&1 or dist[x][y]!=k:continue
                        for m in paths(x,y,k,(s|r)^(1<<x)^(1<<y)):
                            assert m.bit_count()==L+1
                            f=sum((m>>z&1) and (m>>w&1) for z,w in g['edges'])-L
                            assert 0<=f<=(L+3)//2
                            ch[f]+=1
    chord=sum(c*k for c,k in ch.items())
    assert sum(ch.values())==T and chord==2*U
    tree=one=two=F(0)
    e=L+1
    # Shortest unicyclic supports have leading square-free term -3,
    # and the entire higher-order part is smaller at this t.
    rem=72*((2+t)*(1+t)**e-2+t*(2+t)*(1+t)**e)
    assert 0<rem<3
    for l in range(L,n):
        v=counts[l]
        if not v:continue
        # Sum of chords over all common trees of this size.
        c0=chord if l==L else v*((l+3)//2)
        tree+=(v-(rho*T1 if l==L else 0))*rho**l
        # 72 terms suffice for the normalized iid determinant on a unicycle.
        one+=72*t**l*(1+t)**l*(2+t)**(l-L)*((c0*z if l>L else 0)+v*(l+3)*z*z)
        # First ear of length i, then an ear returning to an l+i vertex set.
        # Separate the case of two chords on a shortest tree.
        if l==L:
            twice=sum(w*c*(c-1) for c,w in ch.items())
            second=twice*p*p+c0*p*(l+1)*p*p
        else:second=c0*p*(l+1)*p/2
        second+=v*(l+3)*p*p*(l+2)*p/2
        two+=p**l*second/2
    hi=tree+one+two
    dest=R/'controls' if n<=36 else R
    chain=js(dest/f'{name}.chain.json')
    prior=F(chain['bounds']['0'])
    # At the forest grid origin use the exact count of shortest tree chords
    # on each marked pairing. A union bound is sharper than worst-case chords.
    err=F(chain['by_t']['1/10000']['error'])
    units={int(k):F(v) for k,v in chain['by_t']['1/10000']['unit'].items()}
    facts={(l,t0,t1,tn,u) for *_,l,t0,t1,tn,u,c0,r0 in opts}
    def positive(l,t0,t1,tn,u):
        return rho**l*((t0+(t0-t1)*rho)/(1+t)-2*u*p-t0*(l+3)*p*p)+tn*units[l+1]
    new=min(positive(*r) for r in facts)-err
    lower=max(prior,new)
    assert 0<lower<=hi
    if n<=36:
        k,Z,events=next(laws(f'laws/{name}.bin',{i//3}))
        law=[sum(w*t**s for (s,h),w in col.items() if h==0) for col in events[i%3]]
        true=ratio(law)
        assert lower<=true<=hi and lower<=F(js(R/f'{name}.minimum.json')['minima']['forest']['value'])<=hi
    out=dict(name=name,q='0',t=str(t),gid=0,marks=row[:4],id=i//3,pairing=i%3,L=L,T=T,Tnext=Tnext,
             chord_histogram=dict(ch),tree_majorants=counts,tree_term=str(tree),unicycle_term=str(one),
             two_ears_term=str(two),upper=str(hi),lower_at_gid0=str(lower),decimal=dec(hi),
             first_unicycle_remainder=str(rem),prior_lower=str(prior),chord_sum_lower=str(new))
    (dest/f'{name}.forest_upper.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('FOREST_CEILING',name,'L',L,'trees',T,'chords',sorted(ch.items()),'lower',dec(lower),'upper',dec(hi),'ratio',dec(hi/lower),flush=True)
for name in sys.argv[1:]:witness(name)
