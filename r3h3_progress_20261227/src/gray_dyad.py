"""Cross-check a dyadic Gray computation against the total polynomial, orbit
equalities, the 15 exact marked laws and (when present) an odd modulus."""
from fractions import Fraction as F
from hashlib import sha256
from decimal import Decimal,getcontext
from pathlib import Path
import sys,json,math,itertools
from readlaw import grid,quad,ratio,poly_eval
import gray_boundary
getcontext().prec=30
R=Path('results')
def run(path):
    data=Path(path).read_text().splitlines()
    params=list(map(int,data[0].split()))
    rational=len(params)==7
    wide=len(params)==6 or rational
    if rational:
        num,a,zn,b,bits,scale,total=params
        assert scale==num**54 and bits==256 and 2<=a<=100 and 1<=b<=10 and not a%(b*b)
        assert num==1 or (num,a,zn,b) in ((4,9,2,3),(3,4,3,2))
        q=F(num,a);x=F(zn,b);t=x/q
        assert 0<t<=10 and num**15*(1+t)**27<2**94
        assert 1<=zn<=10 and zn*a//b<=10
    elif wide:
        num,a,zn,b,d,total=params
        assert d==3*(27 if (a,b)==(1,1) else 15*a)+9*a
        q=F(num,1<<a);x=F(zn,1<<b);t=x/q
        scale=(1<<d)*q**54
        assert scale.denominator==1
        scale=int(scale)
    else:
        a,b,d,total=params
        assert d==45*(max(a,2*b)-a)
        scale=1<<d
    if a and not wide:
        q=F(1,1<<a);x=F(1,1<<b);t=x/q
    elif not a:
        assert not b and not d
        q=F(0);x=F(0);t=F(1)
    gid=grid().index((q,t))
    U=1<<(256 if rational else 192 if wide else 128)
    # This check makes the use of a single 2^k residue unambiguous.
    P={(k,h):v for k,h,v in gray_boundary.rows(R/'Gray.Z')}
    true=sum(v*q**h*t**k for (k,h),v in P.items())*scale
    assert true.denominator==1 and true>0 and true%U==total
    # The raw file stores the total and ONLY single-event and joint
    # masses, not complements. For a fixed pair, isolation of either
    # endpoint rules out connection. Closed edges dominate iid(r) for
    # r=1/(1+t). Distinct cubic vertices touch at least 5 different edges.
    # This also works when the known total has one more bit than U.
    iso=1/(1+t)
    event_cap=true*(1-2*iso**3+iso**5)
    assert 0<event_cap<U
    residue=total
    total=int(true)
    L,reps=gray_boundary.read()
    g=json.loads(Path('data/Gray.json').read_text())
    raw=gray_boundary.rows('data/Gray.aut')
    labels={}
    for i,j in itertools.combinations(range(54),2):
        if (i,j) in labels:continue
        for z in raw:labels[tuple(sorted((z[i],z[j])))]=(i,j)
    assert len(labels)==math.comb(54,2)
    # Check all marked pair orbits, and the edge marginal via d/dz.
    length=sum(k*v*q**h*t**k for (k,h),v in P.items())*scale
    edge=((1+x)*length/(81*t)-total)/(q-1)
    assert edge.denominator==1
    odd=[]
    for f in sorted(Path('graydata').glob(f'g{q.numerator}_{q.denominator}_{t.numerator}_{t.denominator}_*.mod')):
        rows=gray_boundary.rows(f)
        assert len(rows)==len(data)
        m,q0,x0,z,deriv=rows[0];unscale=pow(q0,-54,m)*scale%m
        assert z*unscale%m==total%m
        assert deriv*x0*unscale%m==int(length)%m
        odd.append((m,unscale,rows))
    assert len(data)==3*len(reps)+1
    compare=0;count=0;seen={};winner=None;ties=0;checked=[];adj=0
    for j,s in enumerate(data[1:]):
        i,r,y,z,w=map(int,s.split())
        assert i*3+r==j
        assert 0<=w<=min(y,z)<=max(y,z)<=event_cap
        law=[total-y-z+w,y-w,z-w,w]
        assert 0<min(law) and sum(law)==total
        for m,unscale,rows in odd:
            ii,rr,Y,Z,W=rows[j+1]
            assert (ii,rr)==(i,r) and [v%m for v in (y,z,w)]==[v*unscale%m for v in (Y,Z,W)]
        if (i,r) in L:
            for A,v in zip(L[i,r],law):
                assert v==scale*sum(c*q**h*t**k for (k,h),c in A.items())
            compare+=1
        u,v,k,l=quad(reps[i],r)
        for e,h in [(tuple(sorted((u,v))),y),(tuple(sorted((k,l))),z)]:
            key=labels[e]
            assert seen.setdefault(key,h)==h
            if list(e) in g['edges']:
                assert edge==h;adj+=1
        value=ratio(law)
        if value<=0:
            print('ALERT',q,t,i,r,u,v,k,l,law,value,flush=True)
            raise RuntimeError('Stop for independent exact verification')
        mult=reps[i][4]
        count+=mult
        checked.append((i,r,mult,*law))
        if winner is None or value<winner[0]:winner=(value,i,r,law);ties=0
        if value==winner[0]:ties+=mult
    assert count==g['quads'] and compare==15 and adj and len(seen)==len(set(labels.values()))
    value,i,r,law=winner
    dest=R/f'Gray.g{gid}.events'
    payload='id pairing mult Z00 Z10 Z01 Z11\n'+''.join(' '.join(map(str,row))+'\n' for row in checked)
    if dest.exists():assert dest.read_text()==payload
    dest.write_text(payload)
    out=dict(name='Gray',q=str(q),t=str(t),index=gid,scale=scale,
        modulus=U if a else None,verified_total_bits=total.bit_length(),independent_odd_moduli=[m for m,u,d in odd],
        sha256_dyadic=sha256(Path(path).read_bytes()).hexdigest(),sha256_events=sha256(dest.read_bytes()).hexdigest(),
        count=count,reps=len(reps),pair_classes=len(seen),edge_derivative_checks=adj,
        independent_polynomial_comparisons=compare,scaled_Z=total,min_covariance=str(value),
        decimal=gray_boundary.scientific(value),id=i,pairing=r,marks=quad(reps[i],r),
        ties=ties,scaled_Z00_Z10_Z01_Z11=law)
    details=R/f'Gray.g{gid}.json'
    if wide:
        out['sha256_rational' if rational else 'sha256_wide']=out.pop('sha256_dyadic')
        out['total_residue']=residue
        out['event_cap']=str(event_cap)
        out['total_exceeds_residue_modulus']=total>=U
        if details.exists() and json.loads(details.read_text()).get('modulus')!=U:
            details=R/f'Gray.g{gid}.wide_check'
    details.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('GRAY RATIONAL' if rational else 'GRAY DYADIC' if a else 'GRAY FOREST',gid,q,t,'bits',total.bit_length(),'paired',count,'direct',compare,'odd',len(odd),'minimum',out['decimal'],'at',out['marks'],flush=True)

if __name__=='__main__':
    for p in sys.argv[1:]:run(p)
