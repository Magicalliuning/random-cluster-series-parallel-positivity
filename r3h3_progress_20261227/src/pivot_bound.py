"""Transfer simultaneous-pivot lower bounds to q<1 via an exact second
moment estimate. The product measure has odds lambda*t. Every comparison
is rational. The decimal column is for reading only."""
import json,sys,math,time
from decimal import Decimal,localcontext
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from readlaw import grid,laws,quad
R=Path('results')
def num(f):return [tuple(map(int,x.split())) for x in open(f)]
def sci(x):
    with localcontext() as ctx:
        ctx.prec=16
        return format(Decimal(x.numerator)/Decimal(x.denominator),'.12E')
def ceilroot(y,scale=10**48):
    assert y>=0
    a,b=y.as_integer_ratio()
    r=math.isqrt(a*(scale**2)//b)
    if r*r*b<a*scale**2:r+=1
    assert r*r*b>=a*scale**2
    return F(r,scale)
def penalty(m,q,y=None):
    # concentration bound for a product tilt: the 1/16 bound is the
    # variance of (X-EX)*(Y-EY), not its uncentred second moment.
    d=(1-q)/(1+q)
    b=F(m,4)*d*d/(1-d)**2 if y is None else m*y*(1-y)*d*d/(1-2*d*y+d*d*y)
    if b>=1:return None
    a=b/(1-b)
    return (ceilroot(a)+a)/4
def validate_small(name,g,base,D,vals):
    # At the percolation knots compare ALL stored pivotal scores with
    # complete independent marked laws evaluated at q=1.
    n,m=g['n'],g['m']
    if n<=36:
        it=((3*i+p,law[p]) for i,_,law in laws(f'laws/{name}.bin') for p in range(3))
    elif name=='Gray':
        from gray_boundary import read
        it=((3*i+p,w) for (i,p),w in read()[0].items())
    else:return 0
    total=0
    T=[([u**h*v**(m-h) for h in range(m+1)],(u+v)**(2*m-D)) for u,v,d in base]
    for k,w in it:
        x=[[0]*(m+1) for _ in range(4)]
        for r,A in enumerate(w):
            for (e,h),z in A.items():x[r][e]+=z
        for j,(weights,den) in enumerate(T):
            a,b,c,d=[sum(z*y for z,y in zip(weights,l)) for l in x]
            assert a*d-b*c>=den*vals[k][j]>=0,(name,k,j)
            total+=1
    return total
def analyse(name):
    start=time.process_time()
    meta=json.loads(Path(f'data/{name}.json').read_text())
    n,m=meta['n'],meta['m']
    E=set(map(tuple,meta['edges']))
    reps=num(f'data/{name}.reps')
    p=iter(num(R/f'{name}.pivots'))
    lim,D,count,length=next(p);assert length==len(reps)*3 and lim<=11 and D==28
    base=[next(p) for _ in range(count)]
    assert all((a+b)**D==z for a,b,z in base)
    vals=[];mult=[];argmin=[None]*count
    for i,t in enumerate(p):
        assert len(t)==2*count+3 and t[0]*3+t[1]==i and reps[t[0]][4]==t[2]
        marks=quad(reps[t[0]],t[1])
        for j,(pivot,z) in enumerate(zip(t[3::2],t[4::2])):
            u,v=divmod(pivot,n)
            assert 0<=z<=base[j][2]//4
            if z:
                assert u in marks and (min(u,v),max(u,v)) in E
            if argmin[j] is None or z<argmin[j][0]:argmin[j]=(z,i,pivot)
        vals.append(t[4::2]);mult.append(t[2])
    assert len(vals)==length and sum(mult)==meta['quads']
    checked=validate_small(name,meta,base,D,vals)
    qr=grid();rc=[]
    M=[v[0] for v in argmin];maxs=[max(v[j] for v in vals) for j in range(count)]
    worst={str(F(a,b)):sci(F(t[0],z)) for (a,b,z),t in zip(base,argmin)}
    Lmax=max(line[6] for line in num(R/f'{name}.low'))
    short=(Lmax-1)//2+3
    def factors(pl,ph):
        assert 0<pl<=ph<1
        out=[]
        for a,b,z in base:
            w=F(a,a+b)
            # For a single p at most one side is below one. An interval's
            # minimum is the lesser of the two endpoint penalties.
            f=min(F(1),(pl/w)**D,((1-ph)/(1-w))**(lim+2))
            out.append(f/z)
        return out
    def uniform(pl,ph):
        ans=max((y*z,j) for j,(y,z) in enumerate(zip(factors(pl,ph),M)))
        # -1 denotes the pivot at the short arm of a minimal overlap tree.
        return max(ans,(pl**Lmax*(1-ph)**short,-1))
    extra={};partial={};counts=Counter()
    for k,(q,t) in enumerate(qr):
        if not q:continue
        y=(1+q)*t/(2+(1+q)*t)
        loss=penalty(m,q,y)
        if loss is None or loss>=F(1,4):continue
        W=factors(y,y)
        b,j=max((v*z,j) for j,(v,z) in enumerate(zip(W,M)))
        b=max(b,y**Lmax*(1-y)**short)
        if b>loss:
            extra[k]=b-loss
            continue
        # Where a single common comparison fails, choose the most useful
        # knot for each pairing. Use integer thresholds even for small gaps.
        cuts=sorted(((maxs[j]*w,j,int(loss//w)) for j,w in enumerate(W) if maxs[j]*w>loss),reverse=True)
        if not cuts:continue
        good=0;mr=[None]*count;certified=[]
        for i,r in enumerate(vals):
            for x,j,z in cuts:
                if r[j]>z:
                    if mr[j] is None or r[j]<mr[j]:mr[j]=r[j]
                    good+=mult[i];certified.append(i)
                    break
        if not good:continue
        lb=min(z*W[j] for j,z in enumerate(mr) if z is not None)-loss
        assert lb>0
        if good==meta['quads']:extra[k]=lb
        else:partial[k]=(good,lb,certified)
    # Uniform near-one strips on the ENTIRE specified t intervals.
    intervals={}
    for left,right in [(F(1,2),F(2)),(F(1,10),F(10)),(F(1,100),F(2*10**4))]:
        found=None
        for d in range(1,100):
            q=1-F(1,10**d);lam=(1+q)/2
            loss=penalty(m,q)
            if loss is None:continue
            knots=sorted(set([left,right]+[F(a,b) for a,b,z in base if left<F(a,b)<right]))
            # Use multiplicative bisection surrogates t*(1+1/4).
            more=[]
            for a,b in zip(knots,knots[1:]):
                more.append(a);x=a
                while x*F(5,4)<b:
                    x*=F(5,4);more.append(x)
            more.append(knots[-1])
            p0=lambda t:t/(1+t)
            ratios=[]
            for a,b in zip(more,more[1:]):
                lo=lam*a/(1+lam*a);hi=p0(b)
                low,j=uniform(lo,hi)
                if low<=loss:break
                ratios.append((str(a),str(b),str(low-loss),j))
            else:
                found=dict(d=d,lower=str(min(F(r[2]) for r in ratios)),pieces=ratios)
                break
        intervals[str(left)+'..'+str(right)]=found
    # Independently compare all positive near-one claims with exact laws on
    # the smaller validation graphs and common Gray polynomial representatives.
    if n<=36 or name=='Gray':
        if n<=36:it=((3*i+p,law[p]) for i,_,law in laws(f'laws/{name}.bin') for p in range(3))
        else:
            import gray_boundary
            it=((3*i+p,w) for (i,p),w in gray_boundary.read()[0].items())
        cells={i:w for i,w in it}
        for k in set(extra)|set(partial):
            if k in partial:
                _,lower,group=partial[k];target=set(group)&cells.keys()
            else:target=cells.keys();lower=extra[k]
            q,t=qr[k];a,b=q.as_integer_ratio();u,v=t.as_integer_ratio();H=m-n+1
            X=[a**j*b**(H-j) for j in range(H+1)];Y=[u**j*v**(m-j) for j in range(m+1)]
            W={(i,j):y*x for i,y in enumerate(Y) for j,x in enumerate(X)}
            for i in target:
                m0,m1,m2,m3=(sum(z*W[ix] for ix,z in p.items()) for p in cells[i])
                assert (m0*m3-m1*m2)*lower.denominator>=lower.numerator*(m0+m1+m2+m3)**2
                checked+=1
    out=dict(name=name,limit=lim,degree=D,paired=meta['quads'],knots=base,minimum_numerators=M,Lmax=Lmax,short=short,
             minimum_witness=argmin,percolation_decimals=worst,checked=checked,
             bounds={k:str(v) for k,v in extra.items()},
             partial={k:(w,str(lb)) for k,(w,lb,z) in partial.items()},intervals=intervals)
    (R/f'{name}.near.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    with (R/f'{name}.near.partial').open('w') as f:
        for k,(w,lb,z) in sorted(partial.items()):
            flags=bytearray((length+7)//8)
            for a in z:flags[a//8]|=1<<(a%8)
            print(k,w,flags.hex(),file=f)
    print('NEAR',name,'piv_min_1',worst['1'],'piv_min_2',worst['2'],'full',len(extra),'partial',len(partial),
          'checked',checked,'intervals',[v['d'] if v else None for v in intervals.values()],
          'cpu',round(time.process_time()-start,2),flush=True)
    for q in (F(999999,1000000),F(999,1000)):
        print('  q',q,'all marks at',','.join(str(qr[k][1]) for k in sorted(extra) if qr[k][0]==q),
              'critical probes',[(str(qr[k][1]),w) for k,(w,l,z) in partial.items() if qr[k][0]==q and qr[k][1] in (F(1),F(2))],flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:analyse(name)
