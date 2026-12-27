"""Short readback of the first three q-layers already stored, no new DP or grid search."""
from fractions import Fraction as F
import csv, json, sys
from pathlib import Path
from readlaw import laws,quad
from gray_boundary import read
if not __debug__:raise RuntimeError('assertions required')
R=Path('results');D=Path('data')
N=['Heawood','MobiusKantor','Pappus','Desargues','Nauru','TutteCoxeter','Gray']
def rows(n):
    if n=='Gray':
        L,rep=read()
        for (i,j),v in sorted(L.items()):yield i,j,rep[i],v
    else:
        rep=[tuple(map(int,s.split())) for s in open(D/f'{n}.reps')]
        for i,_,sub in laws(f'laws/{n}.bin'):
            for j,v in enumerate(sub):yield i,j,rep[i],v
def main():
    C=[];sample=[]
    for name in N:
        g=json.loads((D/f'{name}.json').read_text());m=g['m'];H=m-g['n']+1
        girth=g['girth'];qmax=g['quads'] if name!='Gray' else 1134
        rec=list(rows(name))
        vals=[F(1,10),F(1),F(10)]
        for t in vals:
            a,b=t.as_integer_ratio()
            weights=[a**k*b**(m-k) for k in range(m+1)]
            c=[[0,0,0] for _ in range(3)]
            total=None;lo=None;v1lo=None;v1hi=None;kk=0
            for i,j,rep,v in rec:
                W=[[0]*4 for h in range(3)]
                for r,d in enumerate(v):
                    for (k,h),val in d.items():
                        if h<3: W[h][r]+=weights[k]*val
                Z=list(map(sum,W))
                if total is None:total=Z
                assert total==Z
                for h in (1,2):
                    cmin=max(h,(girth*((1<<h)-1)+(1<<(h-1))-1)//(1<<(h-1)))
                    assert b*cmin*Z[h]<=a*(H-h+1)*Z[h-1]
                # D(q) and Z(q)^2 through order 2, using the four joint cells.
                B=[sum(Z[k]*Z[h-k] for k in range(h+1)) for h in range(3)]
                A=[sum(W[k][0]*W[h-k][3]-W[k][1]*W[h-k][2] for k in range(h+1)) for h in range(3)]
                v0=F(A[0],B[0])
                v1=(A[1]-v0*B[1])/B[0]
                v2=(A[2]-v0*B[2]-v1*B[1])/B[0]
                assert v0>0 and min(A)>=0
                # Independent first derivative from marginal and joint changes.
                x,y=map(lambda k:F(W[0][k]+W[0][3],Z[0]),(1,2))
                u=F(W[0][3],Z[0])
                assert v0==u-x*y
                assert v1==((W[1][3]-u*Z[1])-y*(W[1][1]+W[1][3]-x*Z[1])-x*(W[1][2]+W[1][3]-y*Z[1]))/Z[0]
                for k,z in enumerate((v0,v1,v2)):c[k][(z>0)-(z<0)+1]+=rep[4]
                kk+=rep[4];lo=v0 if lo is None else min(lo,v0)
                vr=(v1,i,j,quad(rep,j),W,v0,v2)
                if v1lo is None or vr<v1lo:v1lo=vr
                if v1hi is None or vr>v1hi:v1hi=vr
            assert kk==qmax and c[0]==[0,0,qmax]
            if name!='Gray' and t==1:
                obj=json.loads((R/f'{name}.minimum.json').read_text())
                assert lo==F(obj['minima']['uniformForest']['value'])
            C.append(dict(graph=name,t=str(t),paired=kk,constant_positive=c[0][2],linear_negative=c[1][0],
                          linear_zero=c[1][1],linear_positive=c[1][2],quadratic_negative=c[2][0],
                          quadratic_zero=c[2][1],quadratic_positive=c[2][2],minimum_constant=str(lo)))
            for tag,rv in [('minimum',v1lo),('maximum',v1hi)]:
                v1,i,j,marks,W,v0,v2=rv
                sample.append(dict(graph=name,t=str(t),extreme_linear=tag,index=i,pairing=j,marks=marks,
                    q_coefficients=list(map(str,(v0,v1,v2))),weights_scaled_by=b**m,layers=W))
            if t==1:print('UNIT',name,kk,c[1],c[2],flush=True)
    with (R/'q_zero.tsv').open('w') as f:
        wr=csv.DictWriter(f,fieldnames=C[0].keys(),delimiter='\t',lineterminator='\n')
        wr.writeheader();wr.writerows(C)
    (R/'q_zero.json').write_text(json.dumps(sample,indent=2,sort_keys=True)+'\n')
    print('Q_ZERO_OK',len(C),len(sample))
if __name__=='__main__':main()
