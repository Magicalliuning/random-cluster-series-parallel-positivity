"""Rigorous tails for the graphs without a full partition-polynomial sweep.
All acceptance and comparisons use integers / fractions.Fraction."""
from fractions import Fraction as F
from math import comb
from collections import Counter,defaultdict
from decimal import Decimal,getcontext
from pathlib import Path
import json,sys
from readlaw import grid
from flow import bound
from functools import lru_cache
from sharpen import low_margin,high_margin,contraction_floor
from cluster import Cluster,rank_gap,tau_table
from resistance import Resistance
getcontext().prec=25
sys.set_int_max_str_digits(100000)
def sci(x):
    return f'{Decimal(x.numerator)/Decimal(x.denominator):.14E}'

def tail(M,k,t):
    # Absolute total tail of (1+t)^M, by geometric comparison.
    if k>M:return F(0)
    ratio=t*F(M-k,k+1)
    if ratio>=1:return None
    return comb(M,k)*t**k/(1-ratio)

def exactrows(path):
    return [tuple(map(int,s.split())) for s in open(path)]

def lower_order(g):
    p=next(j for j in range(1,500) if j>=2*sum((1+F(8,j))**i for i in range(g//2)))
    return p+4

def go(name,min_vertices=9,folder='results'):
    g=json.loads(Path(f'data/{name}.json').read_text());n=g['n'];m=g['m']
    dst=Path(folder)
    dst.mkdir(exist_ok=True)
    low,high,fr=[exactrows(f'results/{name}.{suffix}') for suffix in ('low','high2','forest')]
    assert len(low)==len(high)==len(fr)
    assert sum(a[4] for a in low)==g['quads']
    lowtable={};hi=defaultdict(dict)
    fr_min=F(n);diamprod=0
    for l,h,f in zip(low,high,fr):
        assert l[:5]==h[:5]==f[:5]
        L,T=l[6:8];K,B,B1,B2,bridges=h[5:]
        lowtable[L]=min(lowtable.get(L,T),T)
        hi[K][B,B1,bridges,B2]=l[:4]
        fr_min=min(fr_min,F(f[8],f[9]));diamprod=max(diamprod,f[5]*f[6])
    g0=g['girth'];floor=lower_order(g0)
    cap=bound(name,max(hi)+2)
    limits={'Foster':14,'Tutte12Cage':9,'Harries':11,'Gray':27}
    assert cap['limit']<=limits.get(name,n//2)
    # All connected j-surplus subgraphs have at least tree_lb[j] spanning
    # trees. Each edge outside the bridges appears half the time in the
    # binary cycle space. Count spanning trees by deleting one nonbridge.
    H=m-n+1;tree_lb=tau_table(n,g0,False);coeff=[F(1)]
    for j in range(1,H+1):
        coeff.append(F(comb(H,j),tree_lb[j]))
    def opts(s):
        return tuple(tuple(map(int,b.split('.'))) for b in s.split(',')) if s!='-' else ()
    by_distance={};local=set();tau=None;effective=[]
    rows=Path(f'results/{name}.minors').read_text().splitlines()
    assert len(rows)==len(fr)
    for f,s in zip(fr,rows):
        line=s.split();a,b,c,d,mul,T,c1,c2,delta,w=map(int,line[:10])
        assert f[:5]==(a,b,c,d,mul) and w==max(2*c1-delta,2*c2+delta)
        if tau is None:tau=T
        assert T==tau
        prod=f[5]*f[6]
        ratio=max(F(w,T),F(f[8],f[9]))
        effective.append(((a,b,c,d),ratio))
        by_distance[prod]=min(by_distance.get(prod,ratio),ratio)
        local.add((prod,*sorted(map(opts,line[10:]))))
    local=sorted(local,reverse=True)
    assert min_vertices in (9,10)
    contraction,bd=contraction_floor(g0,n,F(cap['flow']),min_vertices)
    clu=Cluster(n,g0,bd,min_vertices);R=Resistance(g,effective)
    assert R.tau==tau and R.min_ratio==min(by_distance.values())
    assert coeff==R.Chi and coeff[1]==F(H,g0)
    # Check *each* surplus class against the independent total law when
    # present. In particular an index of -1 here would fail immediately.
    if name=='Gray':
        total={(k,h):v for k,h,v in exactrows('results/Gray.Z')}
    elif n<=36:
        from readlaw import laws
        total=next(laws(f'laws/{name}.bin'))[1]
    else:total=None
    if total is not None:
        for j in range(H+1):
            v=F(total.get((n-1+j,j),0),tau)
            assert R.Clo[j]<=v<=coeff[j],(name,j,v,R.Clo[j],coeff[j])
    clu.write(dst/f'{name}.shores')
    R.write(dst/f'{name}.resistance')
    ranges={K:tuple((min(v[i] for v in options),max(v[i] for v in options)) for i in (0,1,3))
            for K,options in hi.items()}
    def highfloor(K):return max(K+min_vertices-2,contraction,clu.first_mass)
    def lowtest(t,q=F(0)):
        vals=[]
        for L,T in lowtable.items():
            k=max(L+5+rank_gap(g0),floor);r=tail(2*m,k,t)
            y=max(low_margin(L,T,floor,t,rank_gap(g0)),clu.low(L,T,floor,t,q))
            v=max(y,(T*t**L-r)/(1+t)**(2*m)) if r is not None else y
            if v<=0:return None
            vals.append(v)
        return min(vals)
    def cross(q,t):
        if t<1:return None
        x=q*t
        U=F(0)
        for c in reversed(coeff):U=c+x*U
        factor=(t/(1+t))**(n-1)/(t*U)
        forden=(1+t)**2
        forest=min(ratio*factor-d/forden for d,ratio in by_distance.items())
        # Unconditioned arm exchange at positive q. Different orientations
        # have disjoint outputs. Within one orientation use the best single
        # pair of paths, NEVER the sum of cyclic output masses.
        def W(p):return ((1+x)**p-1)/x if x else F(p)
        occupied=t*(1+x)**2/(1+t*W(3))
        @lru_cache(None)
        def best_arm(choices):
            return max((occupied**e/(1+t*W(p)) for e,p in choices),default=F(0))
        direct=1
        for d,left,right in local:
            direct=min(direct,best_arm(left)+best_arm(right)-d/forden)
            if direct<=max(forest,0):break
        v=max(forest,direct)
        return v if v>0 else None
    def hightest(q,t):
        if not q or q*t<=1:return None
        u=1/(q*t);U,V=u.as_integer_ratio();a,b=q.as_integer_ratio()
        win=None
        for K,options in hi.items():
            r=tail(2*m,highfloor(K),u)
            if r is None:return None
            # Minimize the two leading terms exactly using a common denominator.
            score,B,N1,br,N2=min((B*V*b+U*((2*m-K)*B*b+N1*b-(b-a)*br),B,N1,br,N2)
                              for B,N1,br,N2 in options)
            main=q*u**K*F(score,V*b)
            base=main-q*q*r
            if base<=0:return None
            row=(base,K,B,N1,br,N2,options[B,N1,br,N2],main)
            if win is None or row<win:win=row
        return (win[0]/(1+u)**(2*m),*win[1:])
    def highupper(q,t,w):
        _,K,B,N1,br,N2,marks,main=w
        u=1/(q*t)
        c2=N2+sum(z*2**i*comb(2*m-i,K+2-i) for i,z in [(K,B),(K+1,N1)])
        c3=comb(m,K+2)//(K+3)+sum(z*2**i*comb(2*m-i,K+3-i) for i,z in [(K,B),(K+1,N1),(K+2,N2)])
        err=q*(c2*u**(K+2)+c3*u**(K+3)+tail(2*m,K+4,u))
        Zlower=1+m*u+comb(m,2)*u*u
        return (main+err)/(Zlower**2),c2,c3
    lowidx=[];highidx=[];crossidx=[];bondidx=[];gridrows=[];fh=None
    clusteridx=[];resistidx=[];exact_grid=[]
    mintest=None;best=None;full=grid()
    for i,(q,t) in enumerate(full):
        vals=[]
        if t<1:
            lt=lowtest(t,q)
            if lt:
                lowidx.append(i);vals.append(lt)
        ct=cross(q,t)
        if ct:
            crossidx.append(i);vals.append(ct)
            if not q and t==10**9:fh=ct
        bt=high_margin(ranges,m,n,q,t,min_vertices,clu.reliable)
        if bt:
            bondidx.append(i);vals.append(bt)
        cl=clu.high(ranges,q,t)
        if cl:clusteridx.append(i);vals.append(cl)
        re=R.margin(q,t)
        if re:resistidx.append(i);vals.append(re)
        z=hightest(q,t)
        if z:
            highidx.append(i);vals.append(z[0])
            if best is None or z[0]<best[0]:best=(z[0],i,z)
        if vals:
            lb=max(vals)
            assert 0<lb<=F(1,4)
            if not q and t==10**9:fh=lb
            mintest=lb if mintest is None else min(mintest,lb)
            gridrows.append((i,str(q),str(t),sci(lb)))
            exact_grid.append((i,str(lb)))
    assert best and fh and lowidx and mintest>0
    v,wid,win=best;q,t=full[wid]
    top,c2,c3=highupper(q,t,win)
    assert mintest<=top and top/v<F(101,100)
    loexp=next(k for k in range(1,101) if lowtest(F(1,10**k)))
    hiexp=next(k for k in range(1,101) if hightest(F(1),F(10**k)))
    # q=1 gives the worst negative tail divided by the leading terms.
    # Also certify the scale threshold without needing second-term monotonicity.
    while any((z:=tail(2*m,highfloor(K),F(1,10**hiexp))) is None or z>=F(1,10**(hiexp*K))*min(x[0] for x in options)
              for K,options in hi.items()):hiexp+=1
    res=dict(name=name,n=n,m=m,girth=g0,paired=g['quads'],flow_check=cap,
        low_nonnegative_below=floor,low_exact_power=loexp,high_exact_power=hiexp,
        L_min=min(lowtable),L_max=max(lowtable),K_min=min(hi),K_max=max(hi),
        forest_ratio_lower=str(min(by_distance.values())),max_distance_product=diamprod,forest_1e9_lb=str(fh),
        tree_count=tau,tree_lb_by_surplus=tree_lb,old_forest_lb=str(fr_min),local_groups=len(local),
        low_indices=lowidx,high_indices=highidx,crossover_indices=crossidx,
        cluster_indices=clusteridx,resistance_indices=resistidx,
        cluster_certificate=clu.info(),resistance_certificate=R.info(),
        backup_polynomials={i:list(clu.backups(i)) for i in range(min(hi),max(hi)+3)},
        bond_indices=bondidx,contraction_floor=contraction,boundary_floor_by_size=bd,
        minimum_vertices_for_negative=min_vertices,
        total_points=len(gridrows),rc_points=sum(q!='0' for i,q,t,y in gridrows),
        grid_min_lower=str(mintest),grid_min_upper=str(top),grid_min_low_decimal=sci(mintest),
        grid_min_high_decimal=sci(top),relative_bracket=sci(top/mintest-1),
        upper_at=dict(q=str(q),t=str(t),gid=wid,K=win[1],B=win[2],N1=win[3],bridges=win[4],N2=win[5],
                      marks=win[6],degree2_cap=c2,degree3_cap=c3))
    (dst/f'{name}.tail.json').write_text(json.dumps(res,sort_keys=True,indent=2)+'\n')
    (dst/f'{name}.tail.grid').write_text('gid q t approx_lower\n'+''.join(' '.join(map(str,r))+'\n' for r in gridrows))
    (dst/f'{name}.tail.exact').write_text('gid lower\n'+''.join(f'{i} {v}\n' for i,v in exact_grid))
    print(name,g['quads'],'floor',floor,'t<=10^-',loexp,'qt>=10^',hiexp,
          'coverage low/high/cross/bond/block/resistance/union/rc',len(lowidx),len(highidx),len(crossidx),len(bondidx),len(clusteridx),len(resistidx),len(gridrows),res['rc_points'],
          'minimum bracket',sci(mintest),sci(top),'relative',sci(top/mintest-1),'forest_t1e9_lb',sci(fh),flush=True)
    return res
if __name__=='__main__':
    args=sys.argv[1:];v0=9
    if args and args[0].startswith('--vertices='):v0=int(args.pop(0).split('=')[1])
    for a in args:go(a,v0)
