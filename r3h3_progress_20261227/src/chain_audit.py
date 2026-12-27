"""Read integer-only path-filter bounds. All acceptance comparisons use rationals."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
from readlaw import grid,quad
from nucleus_audit import raw,integer,exact,dec
import sys,json
if not __debug__:raise RuntimeError('assertions required')
D=Path('data');R=Path('results')
def upper_sqrt(x):
    assert x>=0
    m=10**7
    a=isqrt(x.numerator*m*m//x.denominator)
    return F(a+1,m)
def spectral(t):
    p=1-1/(1+t)**2
    a=1/(2+t);d=t/(2+t);c=upper_sqrt(p)
    h=a*(1+c)+d
    lam=(h+upper_sqrt(h*h+4*a*d*(1-c)))/2
    assert 0<c<1 and c*c>=p and h<=lam<=1
    assert lam*(lam-h)>=a*d*(1-c)
    return p,c,lam
def fixed(name,f,num,base):
    x=f.read_text().splitlines();h=x[0].split()
    b=base[0].split()
    assert h[:2]==b[:2] and h[3]=='96' and h[4:]==b[4:]
    assert h[0]==name and x[1:3]==base[1:3]
    m=int(h[2]);assert 2<=m<=100 and f.name==name+'.fixed'+str(m)
    assert len(x)==num+4
    w=[]
    for i,line in enumerate(x[3:]):
        j,*r=line.split()
        assert j==('sum' if i==num else str(i))
        r=list(map(int,r));assert len(r)==5 and all(0<=a<2**104 for a in r)
        w.append(r)
    assert all(w[-1][i]==sum(v[i] for v in w[:-1])>0 for i in range(5))
    return m,[F(a,2**96) for a in w[-1]]
def encode(arr,n):
    q=0
    for a in arr:q|=1<<a
    return q.to_bytes((n+7)//8,'little').hex()
def run(name,verify=False):
    g=json.loads((D/f'{name}.json').read_text());n=g['n'];h=g['girth'];total=g['quads']
    order,peak,num,mx,fp=raw(name,g)
    base=(R/f'{name}.nuc10').read_text().splitlines()
    P={}
    for f in sorted(R.glob(name+'.fixed[0-9]*')):
        m,r=fixed(name,f,num,base);P[m]=r
        if verify:
            ex,ops=exact(g,order,m)
            assert all(x<=y for x,y in zip(ex,r))
            print('FIXED_EXACT',name,m,'all_five',ops,'rank5_upper_ratio',dec(r[4]/ex[4]),flush=True)
    assert P
    if verify:return
    for f in sorted(R.glob(name+'.inuc[0-9]*')):
        m,r=integer(f,name,peak,num,fp)
        if m not in P or P[m][4]>r[4]:P[m]=r
    folder=R if n>36 else R/'controls'
    av=json.loads((folder/f'{name}.tail.json').read_text())['boundary_floor_by_size']
    marks=[tuple(map(int,s.split())) for s in open(D/f'{name}.reps')]
    data=[];later=[list(map(int,s.split())) for s in open(R/f'{name}.low2')]
    assert len(later)==3*len(marks)
    for i,row in enumerate(open(R/f'{name}.low')):
        a,b,c,d,w,d0,L,T,*_=map(int,row.split())
        assert quad(marks[i//3],i%3)==(a,b,c,d) and marks[i//3][4]==w and T>=1
        assert later[i][:7]==[a,b,c,d,w,L,T]
        T1,nex=later[i][7:9]
        assert 0<=T1<=T and nex>=0
        data.append((w,L,T,T-T1,nex))
    assert sum(r[0] for r in data)==total and len(data)==len(marks)*3
    # Connected rank-5 core has j vertices, j+4 edges, mean degree 2+8/j.
    moore=next(j+4 for j in range(8,n+1) if j>=2*sum((1+F(8,j))**i for i in range(h//2)))
    # Weighted skeleton lemma in CHAINS.md, independently of the Moore inequality.
    J=max(moore,(8*h+2)//3)
    lows={L:min(t for _,l,t,_,_ in data if l==L) for L in set(v[1] for v in data)}
    assert 5*J>=6*(max(lows)+1) and max(lows)+2<=n
    C={L:(L+3-(int(av[L+1]) if L+1<n else 0))//2 for L in set(lows)|{l+1 for l in lows}}
    front=[]
    for L in lows:
        A=sorted({(T,U,v) for _,l,T,U,v in data if l==L})
        small=[]
        for row in A:
            if any(b<=row[1] and c<=row[2] for a,b,c in small):continue
            small.append(row)
            front.append((L,*row))
    assert all(0<=2*C[L]<=L+3 for L in C)
    # Adding a neighbor with two or three tree neighbors decreases
    # the boundary by at least the number of 2-edge excursions at it.
    contacts={}
    for L in C:
        contacts[L]=[]
        for ch in range(C[L]+1):
            r=L+3-2*ch
            v=max(i+3*j for i in range(r//2+1) for j in range((r-2*i)//3+1)
                  if L+1+i+j<=n and (int(av[L+1+i+j]) if L+1+i+j<n else 0)<=r-i-3*j)
            contacts[L].append((ch,v,2*(r-v)))
    @lru_cache(None)
    def gap(t):
        p,c,lam=spectral(t)
        assert p<=F(1,2)
        choices=[(v[4]*(p*lam*256/k)**J/lam**16/2,k) for k,v in P.items() if p*lam*256<=k]
        if not choices:return None
        err,u=min(choices)
        unit={}
        for L in C:
            ext=min((1-p)**i*(1-p**2)**j*(1-p**3)**k for i,j,k in contacts[L])
            unit[L]=t**L/(1+t)**(L+1)*ext
        rho=t/(1+t)
        a,L=min((unit[L]*(T+U*rho)+unit[L+1]*v,L) for L,T,U,v in front)
        return a-err,dict(t=str(t),p=str(p),c=str(c),lam=str(lam),u_num=u,error=str(err),
                worst_L=L,positive=str(a),lower=str(a-err),unit={k:str(v) for k,v in unit.items()}),unit,err
    # Positivity at this endpoint proves the full interval below it, not its optimality.
    a=0;b=400001
    while b-a>1:
        j=(a+b)//2;v=gap(F(j,1000000))
        if v and v[0]>0:a=j
        else:b=j
    limit=F(a,1000000);assert limit>=F(1,10)
    low,endpoint,*_=gap(limit);assert low>0
    by_t={};bounds={};partial={}
    for i,(q,t) in enumerate(grid()):
        if t>F(1,3):continue
        if t not in by_t:
            v=gap(t)
            if v is None:by_t[t]=None
            else:
                lo,entry,unit,err=v
                if lo>0:
                    assert t<=limit and lo<=F(1,4)
                    entry.update(count=total,minimum=str(lo))
                else:
                    rho=t/(1+t)
                    val_by_key={row:unit[row[0]]*(row[1]+row[2]*rho)+unit[row[0]+1]*row[3] for row in {r[1:] for r in data}}
                    assert min(val_by_key.values())==lo+err
                    ids=[j for j,zrow in enumerate(data) if val_by_key[zrow[1:]]>err]
                    cnt=sum(data[j][0] for j in ids)
                    entry.update(count=cnt,mask=encode(ids,len(data)))
                    if cnt:
                        val=min(val_by_key[data[j][1:]] for j in ids)-err
                        assert 0<val<=F(1,4)
                        entry.update(minimum=str(val))
                by_t[t]=entry
        z=by_t[t]
        if not z or not z['count']:continue
        if z['count']==total:bounds[i]=z['minimum']
        else:partial[i]=[z['count'],z['minimum'],str(t)]
    out=dict(name=name,paired=total,J=J,girth=h,limit=str(limit),at_limit=endpoint,
             lower_T=lows,chords=C,excursions=contacts,majorants={k:str(v[4]) for k,v in P.items()},
             by_t={str(t):d for t,d in by_t.items()},bounds=bounds,partial=partial)
    (folder/f'{name}.chain.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('CHAIN',name,'J',J,'limit',limit,'full',len(bounds),'partial',len(partial),
          '1/5,1/3',[(str(t),d['count'] if d else None,dec(F(d['minimum'])) if d and d['count'] else '-') for t,d in by_t.items() if t>=F(1,5)],flush=True)
if __name__=='__main__':
    verify=sys.argv[1]=='--verify'
    for name in sys.argv[1+int(verify):]:run(name,verify)
