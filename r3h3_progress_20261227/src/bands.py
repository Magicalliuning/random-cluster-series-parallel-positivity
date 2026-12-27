"""Continuous crossover certificates. The only division is rational.
Covers every t>=T on the indicated closed interval for z=q*t. See BANDS.md."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from pathlib import Path
from collections import defaultdict
from cluster import tree_number,tau_table,ncuth,Cluster
from sharpen import contraction_floor
from resistance import horner,extra
from flow import bound
from readlaw import grid
import sys,json,time
R=Path('results');D=Path('data')
if not __debug__:raise RuntimeError('assertions required')
sys.set_int_max_str_digits(100000)
def floor(v):return v.numerator//v.denominator
def W(j,z):return ((1+z)**j-1)/z if z else F(j)
def options(x):
    return tuple(tuple(map(int,p.split('.'))) for p in x.split(',')) if x!='-' else ()
def read(n):return [s.split() for s in (R/n).read_text().splitlines()]
def cuts(n,g,bd,A):
    # Each separating bond has a shore of size <=n/2 rooted at one mark.
    out=[0]*(3*n//2+1)
    for e in range(3,n//2+3):
        count=0
        for s in range(max(1,e-2),n//2+1):
            if (s-e)%2 or bd[s]>e:continue
            j=(s+2-e)//2
            assert 0<=j<len(A)
            count+=min(2*tree_number(s-1)//A[j],2*comb(n-1,s-1))
        out[e]=min(count,ncuth(n,n*3//2,e))
    assert out[3]>=2
    return out
def pack(name):
    start=time.process_time()
    g=json.loads((D/f'{name}.json').read_text());n=g['n'];m=g['m'];h=g['girth'];H=m-n+1
    outdir=R/'controls' if n<=36 else R
    p=json.loads((outdir/f'{name}.tail.json').read_text());aut=g['quads']
    assert p['minimum_vertices_for_negative']==10
    c=bound(name,p['K_max']+2)
    assert c==p['flow_check']
    bmin,bd=contraction_floor(h,n,F(c['flow']),10)
    assert bd==p['boundary_floor_by_size'] and min(bd[1:])==3
    A=tau_table(n,h,True);A0=tau_table(n,h,False)
    Q=cuts(n,h,bd,A)
    C=Cluster(n,h,bd,10);assert C.mass==p['cluster_certificate']['negative_high_mass']
    U=[F(comb(H,j),A0[j]) for j in range(H+1)]
    C0=[F(comb(H,j),comb(n-1+j,j)) for j in range(H+1)]
    FH=[F(comb(H-2,j),A[j]) for j in range(H-1)];EF=extra(n,True)
    K={};dist={};arm=set();risk=F(0);total=0;N={}
    records=[read(f'{name}.{s}') for s in ('forest','minors','high2')]
    records.append([s.split() for s in (outdir/f'{name}.resistance').read_text().splitlines()])
    assert records[-1].pop(0)[-1]=='F2_lower_over_tau'
    for u,v,w,o in zip(*records,strict=True):
        assert u[:5]==v[:5]==w[:5] and u[:4]==o[:4]
        ra,rb,f=map(F,o[4:]);assert len(v)==12 and f==max(F(int(v[9]),int(v[5])),F(int(u[8]),int(u[9])))
        assert 0<f<=min(ra,rb)
        risk=max(risk,(ra-f)*(rb-f)/f)
        i,j=sorted(map(int,u[5:7]));total+=int(u[4])
        k,r=map(int,w[5:7]);K[k]=min(r,K.get(k,r))
        co=tuple(map(int,w[6:9]))
        N[k]=tuple(map(min,zip(N.get(k,co),co)))
        row=(i,j,*sorted(map(options,v[10:])))
        assert row[-1] and i>0
        arm.add(row)
        dist[i,j]=min(f,dist.get((i,j),f))
    arm=sorted(arm,reverse=True)
    assert total==aut and min(K)>=3 and max(K)==p['K_max'] and min(K.values())>0
    assert C.first_mass>max(K)+1
    assert min(dist.values())==F(p['forest_ratio_lower'])
    assert all(Q[k]>=v for k,v in K.items())
    # An endpoint-weighted sum of ordinary bonds controls single disconnection.
    @lru_cache(None)
    def M(a):
        x=1/(1+a)
        return horner(Q[1:],x)
    @lru_cache(None)
    def high(a):
        # z>=a, x<=1/(1+a): unnormalized two-copy bound. Each
        # negative has q^2. Evaluate the x^{j-K-1} majorant at its upper end.
        x=1/(1+a);r=2*x-x*x
        mass=horner(C.mass,2*x)
        return 1+floor(max(mass/(2*b*x**(k+1)*(1-x**k)*C.reliable(k,r)) for k,b in K.items()))
    def joint(a,b,t0):
        x=1/(1+a)
        return min(sum(v*C.reliable(i,x)/(F(1,t0)+W(i,b)) for i,v in enumerate(row,k) if v)
                   for k,row in N.items())
    def interval(a,b):
        # t P(X failed) <= min(d, M(a)) for z>=a.
        assert isinstance(a,F) and 0<=a<=b
        cap=M(a)
        @lru_cache(None)
        def cost(i,j):return min(F(i),cap)*min(F(j),cap)
        t0=4*n
        base=min(u/cost(*d) for d,u in dist.items())*F(t0,1+t0)**(n-1)/horner(U,b)
        u1=max(t0,1+floor(1/base))
        hh=(1+a)**2/(F(1,t0)+W(3,a))
        @lru_cache(None)
        def best(opts):
            return max((hh**e/(F(1,t0)+W(k,b)) for e,k in opts),default=F(0))
        u2=t0
        for i,j,left,right in arm:
            v=best(left)+best(right)
            u2=max(u2,1+floor(cost(i,j)/v))
        # Resistance method only when potentially competitive.
        u3=None
        if b<=2:
            rr=risk*horner(FH,b)**2/horner(C0,a)
            def works(t):return t>rr*horner(EF,F(1,t))**2
            if works(min(u1,u2)):
                l=0;r=min(u1,u2)
                while r-l>1:
                    mid=(l+r)//2
                    if works(mid):r=mid
                    else:l=mid
                assert works(r) and (r==1 or not works(r-1))
                u3=r
        u4=max(t0,1+floor(max(cost(*d) for d in dist)/joint(a,b,t0))) if a else None
        val=min(u1,u2,u3 or u2,u4 or u2)
        return dict(a=str(a),b=str(b),T=val,tree=u1,arms=u2,electric=u3,bonds=u4)
    eps=F(1,100)
    basics=[F(0),eps,F(1,50),F(1,20),F(1,10),F(1,5),F(1,4),F(1,3),F(1,2),F(3,4)]
    xs=basics+[F(i,16) for i in range(16,33)]+[F(i,4) for i in range(9,49)]+[F(i) for i in range(13,257)]
    records=[];win=None;need=0
    for a,b in zip(xs,xs[1:]):
        v=interval(a,b)
        need=max(need,v['T'])
        if b>=2:
            hT=high(b)
            win=min(win or (max(need,hT),b,need,hT),(max(need,hT),b,need,hT))
            v.update(high_T=hT)
        records.append(v)
        if b>=12 and (hT<=need or (win and need>=win[0])):break
    allT,top,sT,hT=win
    fft=interval(F(0),F(0))
    sqT=records[0]['T'];qtT=max(r['T'] for r in records if F(r['a'])>=1 and F(r['b'])<=2)
    forest=fft['T']
    sqrt_q=min((F(4,5)/sqT)**2,(eps*F(4,5))**2)
    assert max(v['T'] for v in records if F(v['b'])<=top)==sT
    # Extra positive grid points. An entry is a genuine lower bound for V.
    old=set(p['low_indices']+p['high_indices']+p['crossover_indices']+p['cluster_indices']+p['resistance_indices']+p['bond_indices'])
    bounds={}
    for gid,(q,t) in enumerate(grid()):
        if gid in old or t<1 or q*t<1 or q*t>5000:continue
        z=q*t;x=1/(1+z);r=2*x-x*x;cap=M(z)
        @lru_cache(None)
        def cost(i,j):return min(F(i),cap)*min(F(j),cap)/(1+t)**2
        @lru_cache(None)
        def opt(opts):
            h=(1+z)**2/(1/t+W(3,z))
            return max((h**e/(1+t*W(k,z)) for e,k in opts),default=F(0))
        g0=joint(z,z,t)/t-max(cost(*d) for d in dist)
        g1=q*min(v*x**k*(1-x**k)*C.reliable(k,r) for k,v in K.items())-q*q*min(1,horner(C.mass,r))/2
        g2=F(1)
        for i,j,left,right in arm:
            g2=min(g2,opt(left)+opt(right)-cost(i,j))
            if g2<=0:break
        val=max(g0,g1,g2)
        if val>0:
            assert val<=F(1,4)
            bounds[gid]=str(val)
    result=dict(name=name,order=n,paired=aut,arm_rows=len(arm),forest_T=forest,forest=fft,small_T=sqT,
                bounds=bounds,common_bond_floor=N,
                sqrt_max_q=str(sqrt_q),critical_T=qtT,critical_max_q=str(F(1,qtT)),all_T=allT,
                split=str(top),high_T=hT,low_T=sT,ordinary_cut_cap=Q,risk=str(risk),
                path_T0=4*n,boundaries=bd,intervals=records)
    (outdir/f'{name}.bands.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print('BANDS',name,'forest',forest,'small',sqT,'sqrt_q',sqrt_q,'qt12',qtT,'all',allT,'at',top,'below',sT,'above',hT,
          'rows',len(arm),len(records),'grid',len(bounds),'cpu',round(time.process_time()-start,3),flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:pack(name)
