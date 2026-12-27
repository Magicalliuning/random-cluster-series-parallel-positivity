"""Exact recovery of Gray event weights from pairwise coprime residues.
C++ has the unnormalised Potts sums. Divide by q^54 and clear the weight
denominator *before* recovery. No primality assumption is needed here."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from pathlib import Path
from math import gcd,prod,comb
import json,sys,hashlib
from readlaw import grid,quad,ratio
getcontext().prec=30
N,M,H=54,81,28
base=Path('graydata');R=Path('results')
reps=[tuple(map(int,s.split())) for s in open('data/Gray.reps')]
def inputs(q,t):
    assert 0<q<1 and t>0
    x=q*t;a,b=q.as_integer_ratio();c,d=t.as_integer_ratio()
    # rank>=nullity for simple subcubic graphs, also for every edge subset.
    scale=d**(N-1)*min(x.denominator,(t*x).denominator)**H
    UB=scale*min((1+t)**M,2**M*max(1,t)**(N-1)*max(1,x)**H)
    UB=UB.numerator//UB.denominator
    p=1;paths=[]
    for h in range(1,512,2):
        m=2**46-h
        if gcd(m,p*81*a*b*d*(a-b)*(a-2*b)*(a-3*b))!=1:continue
        target=base/f'g{a}_{b}_{c}_{d}_{h}.mod'
        paths.append((h,m,target))
        p*=m
        if p>UB:break
    assert p>UB
    return scale,UB,p,paths
def plan(q,t):
    scale,b,M,files=inputs(q,t)
    for h,m,f in files:
        if not f.exists():print(h,q.numerator,q.denominator,t.numerator,t.denominator,f)
def numerical(x):
    return f'{Decimal(x.numerator)/Decimal(x.denominator):.16E}'
def solve(q,t):
    gid=grid().index((q,t))
    scale,UB,p,files=inputs(q,t)
    D={};sha={};edge=None
    for h,m,f in files:
        sha[str(f)]=hashlib.sha256(f.read_bytes()).hexdigest()
        with open(f) as src:
            mod,q0,z0,total,deriv=map(int,next(src).split())
            assert mod==m and (q0*q.denominator-q.numerator)%m==0
            assert (z0*(q*t).denominator-(q*t).numerator)%m==0
            unscale=(scale*pow(q0,-N,m))%m
            base=(p//m)*pow(p//m,-1,m)*unscale%p
            part=0
            for i,line in enumerate(src):
                j,r,X,Y,B=map(int,line.split());assert i==3*j+r
                assert 0<=B<m and 0<=X<m and 0<=Y<m
                A=total-X-Y+B,X-B,Y-B,B
                b=D.setdefault(i,[0,0,0,0])
                for k,w in enumerate(A):b[k]=(b[k]+base*w)%p
                part+=1
            assert part==len(reps)*3
    # Force one- and two-pair consistency under independently read automorphisms.
    G=json.loads(Path('data/Gray.json').read_text())
    perms=[tuple(map(int,s.split())) for s in open('data/Gray.aut')]
    lab={}
    for i in range(N):
        for j in range(i+1,N):
            if (i,j) in lab:continue
            for z in perms:lab[min(z[i],z[j]),max(z[i],z[j])]=(i,j)
    assert len(lab)==comb(N,2)
    marginal={};Z=None;count=0
    best=None;checked=[];ties=0
    for i in range(3*len(reps)):
        j,r=divmod(i,3)
        w=D[i];s=sum(w);mult=reps[j][4]
        assert 0<s<=UB and min(w)>0
        if Z is None:Z=s
        assert Z==s
        a,b,c,d=quad(reps[j],r)
        for u,v,y in ((a,b,w[1]+w[3]),(c,d,w[2]+w[3])):
            idx=lab[min(u,v),max(u,v)]
            assert marginal.setdefault(idx,y)==y
        F0=w[0]*w[3]-w[1]*w[2]
        if F0<=0:
            print("ALERT",q,t,j,r,a,b,c,d,w,F0,flush=True)
            raise RuntimeError('requires immediate independent Fraction evaluation')
        count+=mult
        if best is None or F0<best[0]:best=(F0,j,r,w);ties=0
        if F0==best[0]:ties+=mult
        checked.append((j,r,mult,*w))
    assert count==G['quads'] and len(marginal)==len(set(lab.values()))
    assert len({lab[i,j] for i,j in G['edges']})==1
    value=F(best[0],Z**2);assert value==ratio(best[3])
    dest=R/f'Gray.g{gid}.events'
    dest.write_text('id pairing mult Z00 Z10 Z01 Z11\n'+''.join(' '.join(map(str,row))+'\n' for row in checked))
    out=dict(name="Gray",q=str(q),t=str(t),index=gid,scale=scale,upper_bound=UB,
        modulus=p,sha256_inputs=sha,sha256_events=hashlib.sha256(dest.read_bytes()).hexdigest(),
        count=count,reps=len(reps),pair_classes=len(marginal),scaled_Z=Z,min_covariance=str(value),
        decimal=numerical(value),id=best[1],pairing=best[2],marks=quad(reps[best[1]],best[2]),
        ties=ties,scaled_Z00_Z10_Z01_Z11=best[3])
    (R/f'Gray.g{gid}.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('GRAY CERTIFIED',gid,q,t,'residues',len(files),'covered',count,'min',out['decimal'],'at',out['marks'],flush=True)
if __name__=='__main__':
    args=sys.argv[2:]
    assert len(args)%2==0
    for a,b in zip(args[::2],args[1::2]):
        q,t=F(a),F(b)
        if sys.argv[1]=='plan':plan(q,t)
        elif sys.argv[1]=='verify':solve(q,t)
        else:raise SystemExit(2)
