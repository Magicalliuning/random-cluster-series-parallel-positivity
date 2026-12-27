"""Continuous canonical-witness estimates for z in [0,60].
Use a single independent comparison law on each closed subinterval."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from witness_table import S,A,K,D,lower,upper
from resistance import horner
from readlaw import grid
import sys,json
sys.set_int_max_str_digits(100000)
R=Path('results');T0=1000
xs=sorted(set([F(i,64) for i in range(65)]+[F(i,128) for i in range(128,257)]
   +[F(i,32) for i in range(64,129)]+[F(i,8) for i in range(32,113)]+[F(i,4) for i in range(56,121)]
   +[F(i,2) for i in range(60,121)]+[F(1,100),F(1,50),F(1,20),F(1,10),F(1,5),F(1,3)]))
assert len(xs)<781 and xs[0]==0 and xs[-1]==60
slabs=list(zip(xs,xs[1:]))
def table():
    with open('data/witness_intervals.txt','w') as f:
        print(S,A,K,D,len(slabs),file=f)
        for num,(a,b) in enumerate(slabs):
            r=a/(1+a);h=(1+a)**2/(3+3*a+a*a+F(1,T0))
            assert 0<=r<=h<=1
            values=[num]
            for i in range(A+1):
                for j in range(A+1-i):
                    v=h**i*r**j
                    values.extend([lower(v),S-upper(v)])
            values.append(0)
            for k in range(1,K+1):values.append(lower(b/((1+b)**k-1)))
            values.extend([0]*(D+1)**2)
            assert min(values)>=0 and max(values)<=S
            print(*values,file=f)
    print('WBAND_GENERATE',len(slabs),'width',len(values),'T0',T0)
def certify(name):
    raw=R/f'{name}.bands.json'
    if not raw.exists():raw=R/'controls'/f'{name}.bands.json'
    t=json.loads(raw.read_text())
    co=t['ordinary_cut_cap']
    rows=list(tuple(map(int,r.split())) for r in open(R/f'{name}.forest'))
    freq=Counter()
    for r in rows:freq[tuple(sorted(r[5:7]))]+=r[4]
    w=[{} for r in slabs]
    with open(R/f'{name}.wbands') as fp:
        unit,n,total,c=map(int,next(fp).split())
        assert unit==S and n==len(rows) and sum(freq.values())==total==t['paired']
        for line in fp:
            i,a,b,j,size,val=map(int,line.split())
            assert 0<=i<len(slabs) and 0<=j<n and (a,b) not in w[i] and size==freq[a,b]
            assert sorted(rows[j][5:7])==[a,b] and 0<=val<=2*S
            w[i][a,b]=val
    def B(s):
        u=F(1,1+s);return horner(co[1:],u)
    v=[];tol=[]
    for i,(a,b) in enumerate(slabs):
        assert w[i].keys()==freq.keys()
        M=B(a)
        items=[(F(W,S),min(x,M)*min(y,M)) for (x,y),W in w[i].items()]
        tol.append(items)
        best=None
        if min(w[i].values())>0:
            # 1+t must be strictly greater than each rational ratio.
            best=max(T0,max(P//L for L,P in items))
            assert all((1+best)*L>P for L,P in items)
        v.append(dict(a=str(a),b=str(b),T=best))
    old=t['intervals']
    def threshold(z):
        return min([t['all_T']]+([t['high_T']] if z>=F(t['split']) else [])+
                   [s['T'] for s in old+v if s['T'] and F(s['a'])<=z<=F(s['b'])])
    # A midpoint suffices because all subdivision breakpoints are in endpoints.
    end=sorted(set(xs+[F(s['a']) for s in old]+[F(s['b']) for s in old]+[F(t['split'])]))
    intervals=[]
    for a,b in zip(end,end[1:]):
        T=threshold((a+b)/2)
        assert threshold(a)<=T and threshold(b)<=T
        intervals.append(dict(a=str(a),b=str(b),T=T))
    critical=max(s['T'] for s in intervals if F(s['a'])>=1 and F(s['b'])<=2)
    assert critical<=t['critical_T']
    options=[(t['all_T'],t['split'])]
    for j in old:
        if 'high_T' in j:
            k=F(j['b'])
            need=max(s['T'] for s in intervals if F(s['b'])<=k)
            options.append((max(need,j['high_T']),str(k)))
    best,split=min(options)
    bounds={}
    for gid,(q,h) in enumerate(grid()):
        if h<T0 or q*h>60:continue
        z=q*h
        lo=max(min(L/(1+h)-P/(1+h)**2 for L,P in tol[i])
               for i,(a,b) in enumerate(slabs) if a<=z<=b)
        if lo>0:
            assert lo<=F(1,4)
            bounds[gid]=str(lo)
    out=dict(name=name,T0=T0,total=total,all_T=best,split=split,critical_T=critical,critical_max_q=str(F(1,critical)),
             layers=v,combined=intervals,bounds=bounds)
    (raw.parent/f'{name}.wbands.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('WBAND_CHECK',name,'distances',len(freq),'positive_slabs',sum(e['T']!=None for e in v),'grid',len(bounds),
          'critical',critical,'old',t['critical_T'],'all',best,'at',split,'old',t['all_T'],flush=True)
if __name__=='__main__':
    if sys.argv[1]=='table':table()
    else:
        for n in sys.argv[1:]:certify(n)
