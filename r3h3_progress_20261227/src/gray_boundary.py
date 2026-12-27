"""Independent polynomial and exact grid proof for the parallel-line marks of Gray."""
if not __debug__:
    raise RuntimeError('assertions required')
from collections import Counter,defaultdict
from fractions import Fraction as F
from decimal import Decimal,getcontext
from math import comb
from pathlib import Path
from hashlib import sha256
from readlaw import grid,ratio,poly_eval,quad
import json,sys,struct,time
def _no_dup_pairs(pairs):
    obj={}
    for k,v in pairs:
        if k in obj:raise ValueError(f'duplicate JSON key: {k!r}')
        obj[k]=v
    return obj
def _no_float(tok):raise ValueError(f'float forbidden in exact JSON: {tok!r}')
def _no_const(tok):raise ValueError(f'non-finite JSON constant forbidden: {tok!r}')
def _no_bool(x):
    if isinstance(x,bool):raise ValueError('bool forbidden in exact JSON')
    if isinstance(x,dict):
        for v in x.values():_no_bool(v)
    elif isinstance(x,list):
        for v in x:_no_bool(v)
    return x
def _load_strict_json(text):
    return _no_bool(json.loads(text,object_pairs_hook=_no_dup_pairs,parse_float=_no_float,parse_constant=_no_const))
def _load_gray_record(text):
    from gray_metadata import read_exact_record
    return read_exact_record(text,pairs=_no_dup_pairs,no_float=_no_float,no_const=_no_const,no_bool=_no_bool)
getcontext().prec=28
sys.set_int_max_str_digits(100000)
n,m,h=54,81,28
p=Path("results")
def rows(f):return [tuple(map(int,s.split())) for s in open(f)]
def scientific(x):return f'{Decimal(x.numerator)/Decimal(x.denominator):.15E}'
def read():
    L=defaultdict(lambda:[{} for _ in range(4)])
    for i,j,r,k,l,w in rows(p/'Gray.boundary.polys'):
        assert w>0 and (k,l) not in L[i,j][r];L[i,j][r][k,l]=w
    assert len(L)==15
    reps=rows('data/Gray.reps')
    assert sum(reps[i][4] for i,r in L)==1134
    return L,reps
def encode(poly):
    data=bytearray((h*163+m+1)*24)
    for (k,l),w in poly.items():
        i=24*(k+163*l);data[i:i+24]=w.to_bytes(24,'little')
    return int.from_bytes(data,'little')
def go():
    L,reps=read();Z=None
    low=rows(p/'Gray.low');high=rows(p/'Gray.high2')
    forest=[tuple(map(int,s.split()[:10])) for s in open(p/'Gray.minors')]
    proof={};sha=sha256();count=0;anti=0;tp=0;terms=0
    for key,law in L.items():
        i,r=key;W=Counter()
        for v in law:W.update(v)
        if Z is None:Z=W
        assert Z==W and sum(Z.values())==2**m
        f=forest[3*i+r]
        assert Z[n-1,0]==f[5] and law[0][n-2,0]>=f[9]
        l=low[3*i+r];u=high[3*i+r]
        assert l[:5]==u[:5]==f[:5]==quad(reps[i],r)+(reps[i][4],)
        if l[5]==12:anti+=l[4]
        a,b,c,d=map(encode,law);D=a*d-b*c
        assert D>0
        digits=D.to_bytes(24*(2*h+1)*163,'little')
        sha.update(struct.pack('<II',i,r)+digits)
        vals=[int.from_bytes(digits[j:j+24],'little') for j in range(0,len(digits),24)]
        assert max(vals)<=1<<(2*m)
        ll,t=l[6:8];K,B,N1,N2,beta=u[5:]
        assert ll<2*n-3<2*m-K and vals[2*n-3]==Z[n-1,0]*law[0][n-2,0]
        assert not sum(vals[2*n-2:163])
        for j in range(2*h+1):
            v=vals[j*163:(j+1)*163]
            assert not sum(v[:ll]) and v[ll]==t*(j==0)
            assert not sum(v[2*m-K+1:]) and v[2*m-K]==B*(j==2*h+1-K)
            assert v[2*m-K-1]==(j==2*h-K)*((2*m-K)*B+N1-beta)+(j==2*h+1-K)*beta
        proof[key]=ll,t,K,B,vals[2*n-3]
        count+=l[4];terms+=sum(v>0 for v in vals)
    for k in range(m+1):assert sum(v for (b,j),v in Z.items() if b==k)==comb(m,k)
    (p/'Gray.Z').write_text(''.join(f'{k} {b} {c}\n' for (k,b),c in sorted(Z.items())))
    tb=grid()
    order=sorted(range(len(tb)),key=lambda i:(tb[i][1]!=10**9,-tb[i][0],tb[i][1]))
    win=[None,None,None];ties=[0,0,0];work=[0,0,0];candidate=0
    for gid in order:
        q,t=tb[gid];a,b=q.as_integer_ratio();c,d=t.as_integer_ratio()
        A=poly_eval(Z,q,t,m,h)
        for side in ([0] if q else [1,2] if t==1 else [1]):
            limit=(win[side][0]*A*A if win[side] else None)
            for (i,r),(ll,T,K,B,C) in proof.items():
                lo=T*c**ll*d**(2*m-ll)*b**(2*h)
                hi=B*c**(2*m-K)*d**K*a**(2*h+1-K)*b**(K-1)
                fo=C*c**(2*n-3)*d**(2*m-2*n+3)*b**(2*h)
                if limit is not None and lo+hi+fo>limit:continue
                z=[poly_eval(v,q,t,m,h) for v in L[i,r]]
                work[side]+=1
                assert sum(z)==A and z[0]*z[3]-z[1]*z[2]>=lo+hi+fo
                v=ratio(z)
                if v<=0:raise RuntimeError(f'ALERT Gray {q} {t} {i} {r}')
                if win[side] is None or v<win[side][0]:
                    win[side]=(v,i,r,gid,z);ties[side]=0;limit=v*A*A
                if v==win[side][0]:ties[side]+=reps[i][4]
    data=dict(name='Gray',restriction='4 parallel lines',paired=count,diameter_paired=anti,reps=5,
          nonzero_terms=terms,all_coeff_nonnegative=True,tree_count=Z[n-1,0],
          forest_count=sum(v for (k,b),v in Z.items() if b==0),
          sha256_integer_digits=sha.hexdigest(),minima={})
    for j,(v,i,r,gid,z) in enumerate(win):
        q,t=tb[gid]
        data['minima'][('rc','forest','uniformForest')[j]]=dict(
            value=str(v),decimal=scientific(v),id=i,pairing=r,marks=quad(reps[i],r),ties=ties[j],
            index=gid,q=str(q),t=str(t),scaled_Z00_Z10_Z01_Z11=z,fully_compared_rep_points=work[j])
    (p/'Gray.boundary.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print('GRAY PARALLEL',count,'diameter_paired',anti,'nonzero positive coefficients',terms,
          'grid minima',*[scientific(a[0]) for a in win],'checks',work,flush=True)

def compare():
    L,reps=read();count=0
    for file in sorted(p.glob('Gray.g*.events')):
        g=_load_gray_record(file.with_suffix('.json').read_text());q=F(g['q']);t=F(g['t']);scale=g['scale']
        assert type(scale) is int
        a=b=0
        for s in list(open(file))[1:]:
            i,r,mult,*w=map(int,s.split())
            if (i,r) not in L:continue
            raw=[poly_eval(v,q,t,m,h) for v in L[i,r]]
            den=q.denominator**h*t.denominator**m
            assert all(y*scale==z*den for y,z in zip(raw,w))
            a+=mult;b+=1
        assert a==1134 and b==15;count+=1
        print('GRAY CROSS',q,t,'identical parallel laws',b,'paired',a,flush=True)
    assert count
if __name__=='__main__':
    if len(sys.argv)>1:compare()
    else:go()
