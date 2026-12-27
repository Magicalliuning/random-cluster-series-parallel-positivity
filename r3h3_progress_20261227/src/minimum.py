"""Prove graph-level minima for the rational grid using integer lower bounds.
Only the choice of a starting incumbent uses the rounded display field. The
winner and every elimination are checked with integer arithmetic."""
from readlaw import laws,poly_eval,ratio,grid,quad
from decimal import Decimal,getcontext
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import sys,json,hashlib,math,struct,time,os
getcontext().prec=32
sys.set_int_max_str_digits(100000)

def scientific(q):
    return f'{Decimal(q.numerator)/Decimal(q.denominator):.15E}'

def exact(name):
    before=time.process_time()
    meta=json.loads(Path(f'data/{name}.json').read_text());n=meta['n'];m=meta['m'];H=m-n+1;r=Path('results')
    table=grid()
    fpath=Path(f'laws/{name}.bin')
    with fpath.open('rb') as f:
        total={(i%64,i//64):v for i,v in enumerate(struct.unpack('<1280Q',f.read(1280*8))) if v}
    assert sum(total.values())==1<<m
    for k in range(m+1):assert sum(v for (i,h),v in total.items() if i==k)==math.comb(m,k)
    reps=[tuple(map(int,x.split())) for x in open(f'data/{name}.reps')]
    lows=[tuple(map(int,x.split())) for x in open(r/f'{name}.low')]
    highs=[tuple(map(int,x.split())) for x in open(r/f'{name}.high')]
    assert len(lows)==len(highs)==3*len(reps)
    offsfile=r/f'{name}.index'
    offsets=dict(tuple(map(int,s.split())) for s in open(offsfile)) if offsfile.exists() else None
    if offsets is not None:assert len(offsets)==len(reps)
    groups=defaultdict(list);best=[None,None,None];full={};peak=0;maxw=0;raw=0
    with open(r/f'{name}.cert') as f:
        header=next(f).split()
        for s in f:
            z=s.split();assert len(z)==len(header)==21
            i,p,mult,wid,states,nodes,work,neg,pre,bad,fn,tau,two,F1,Z1=map(int,z[:15])
            assert bad==0 and fn==0 and F1>0 and tau==total[n-1,0]
            assert mult==reps[i][4] and 0<=p<3 and (i,p) not in full
            assert Z1==sum(v for (k,h),v in total.items() if not h)
            full[i,p]=mult;raw+=mult*(neg>0)
            lo,hi=lows[3*i+p],highs[3*i+p]
            assert quad(reps[i],p)==lo[:4]==hi[:4] and lo[4]==hi[4]==mult
            L,T=lo[6:8];K,B=hi[5:]
            assert L<2*n-3<2*m-K and 2*H+1-K>0 and min(T,B,two)>0
            # If all coefficients are nonnegative, retain also the forest
            # monomial. Otherwise every other row must be certified nonnegative
            # as a polynomial, and we retain only the unambiguous extreme terms.
            groups[L,K].append((i,p,T,B,tau*two if not neg else 0))
            for j,jj in enumerate((15,17)):
                a=(F(z[jj+1]),i,p,int(z[jj]))
                if best[j] is None or a<best[j]:best[j]=a
            a=(F(F1,Z1**2),i,p,table.index((F(0),F(1))))
            if best[2] is None or a<best[2]:best[2]=a
            peak=max(peak,states);maxw=max(maxw,wid)
    assert len(full)==3*len(reps) and sum(full.values())==meta['quads']
    def get(ids):
        for i,Z,L in laws(fpath,ids,offsets=offsets):
            assert Z==total and i in ids
            yield i,L
    seed={i:L for i,L in get({i for _,i,p,j in best})}
    bounds=[]
    for t,(value,i,p,j) in enumerate(best):
        q,x=table[j]
        assert (q==0)==(t>0)
        z=[poly_eval(c,q,x,m,H) for c in seed[i][p]]
        y=ratio(z)
        assert y>0 and abs(y-value)*10**20<=y,(i,p,j)
        bounds.append(y)
    assert bounds[2]==best[2][0]
    candidate=defaultdict(list)
    ns=[0,0];npaired=[0,0]
    # The common denominator of a law entry is b^H d^m, so every determinant
    # and Z^2 can be compared after clearing b^(2H) d^(2m).
    simple={k:tuple(min(row[j] for row in rows) for j in range(2,5)) for k,rows in groups.items()}
    for gid,(q,t) in enumerate(table):
        a,b=q.as_integer_ratio();c,d=t.as_integer_ratio();z=poly_eval(total,q,t,m,H)
        side=int(not q);r0=bounds[side]
        target=(r0.numerator*z*z)//r0.denominator
        x=[a**h*b**(2*H-h) for h in range(2*H+1)]
        y=[c**k*d**(2*m-k) for k in range(2*m+1)]
        forest=x[0]*y[2*n-3]
        for (L,K),(T0,B0,F0) in simple.items():
            low=x[0]*y[L];high=x[2*H+1-K]*y[2*m-K]
            if T0*low+B0*high+F0*forest>target:continue
            for i,p,T,B,ff in groups[L,K]:
                if T*low+B*high+ff*forest<=target:
                    candidate[i].append((p,gid));ns[side]+=1;npaired[side]+=full[i,p]
    assert min(ns)>0
    winners=[None,None];ties=[0,0];multiplicity=[0,0]
    seen=set()
    for i,L in get(set(candidate)):
        seen.add(i)
        for p,j in candidate[i]:
            q,t=table[j];h=int(not q)
            zz=[poly_eval(c,q,t,m,H) for c in L[p]]
            assert sum(zz)==poly_eval(total,q,t,m,H)
            v=ratio(zz)
            if v<=0:
                raise RuntimeError(f'ALERT {name} {i} {p} {q} {t} {v}')
            if winners[h] is None or v<winners[h][0]:
                winners[h]=(v,i,p,j,zz);ties[h]=0;multiplicity[h]=0
            if v==winners[h][0]:
                ties[h]+=1;multiplicity[h]+=full[i,p]
                winners[h]=min(winners[h],(v,i,p,j,zz))
    assert seen==set(candidate)
    # Uniform unrooted spanning forest, t=1, is also compared exactly from D(0,1).
    v,i,p,j=best[2];q,t=table[j];zz=[poly_eval(c,q,t,m,H) for c in seed[i][p]];assert ratio(zz)==v
    winners.append((v,i,p,j,zz))
    output={'name':name,'n':n,'m':m,'reps':len(reps),'paired':meta['quads'],'peak':peak,'width':maxw,
        'paired_with_rawneg':raw,'tree_count':tau,'forest_count':Z1,'points':len(table),'minima':{}}
    for h,(value,i,p,j,zz) in enumerate(winners):
        q,t=table[j]
        assert value<=bounds[h]
        res=dict(value=str(value),decimal=scientific(value),id=i,p=p,marks=quad(reps[i],p),
                 index=j,q=str(q),t=str(t),scaled_Z00_Z10_Z01_Z11=zz,
                 denominator_law=q.denominator**H*t.denominator**m,incumbent_exact=(value==bounds[h]))
        if h<2:
            res.update(fully_compared_rep_points=ns[h],fully_compared_paired_points=npaired[h],
                       total_rep_points=len(full)*sum(int(not u)==h for u,v in table),
                       ties_rep_points=ties[h],ties_paired_points=multiplicity[h])
        output['minima'][['rc','forest','uniformForest'][h]]=res
    (r/f'{name}.minimum.json').write_text(json.dumps(output,sort_keys=True,indent=2)+'\n')
    print(name,'rawneg',raw,'comparisons',ns,'rc',scientific(winners[0][0]),'f',scientific(winners[1][0]),'uniform',scientific(winners[2][0]),'elapsed',round(time.process_time()-before,2),flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:exact(name)
