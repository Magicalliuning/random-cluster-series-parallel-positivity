"""Integer cross-check for every certified control cell and the 15 Gray boundary laws."""
from pathlib import Path
from fractions import Fraction as F
from readlaw import laws,grid,quad,ratio
from gray_boundary import read,rows,scientific
from witness_audit import decode
import json,sys
if not __debug__:raise RuntimeError('assertions required')
sys.set_int_max_str_digits(100000)
D=Path('data');R=Path('results')
def js(p):return json.loads(p.read_text())
def run(name):
    g=js(D/f'{name}.json');n=g['n'];m=g['m'];H=m-n+1
    folder=R if name=='Gray' else R/'controls'
    ch=js(folder/f'{name}.chain.json')
    nu=js(folder/f'{name}.nucleus.json')
    if name=='Gray':
        L,reps=read();Z={(k,h):v for k,h,v in rows(R/'Gray.Z')}
    else:
        L={};reps=rows(D/f'{name}.reps')
        Z=None
        for i,z,s in laws(f'laws/{name}.bin'):
            if Z is None:Z=z
            assert Z==z
            for p in range(3):L[i,p]=s[p]
    mass=sum(reps[i][4] for i,p in L)
    assert mass==(1134 if name=='Gray' else g['quads'])
    P=list(Z);lut={v:i for i,v in enumerate(P)}
    A={k:[[(lut[j],y) for j,y in b.items()] for b in w] for k,w in L.items()}
    best={};checked=0;total=0;nt=0;cnt=0
    for k,(q,t) in enumerate(grid()):
        l=ch['by_t'].get(str(t))
        j=str(k);lb=F(nu['bounds'].get(j,'0'))
        if not l and not lb and name!='Gray':continue
        mask=decode(l['mask']) if l and 'mask' in l else None
        a,b=q.as_integer_ratio();x,y=t.as_integer_ratio()
        W=[x**h*y**(m-h)*a**r*b**(H-r) for h,r in P]
        z=sum(Z[u]*v for u,v in zip(P,W));s=z*z
        assert z>0
        chain_min=F(l['minimum']) if l and l['count'] else F(0)
        nt+=1
        for (i,p),w in A.items():
            v=[sum(W[j]*y for j,y in r) for r in w]
            assert min(v)>0 and sum(v)==z
            det=v[0]*v[3]-v[1]*v[2]
            assert det>0
            bot=lb
            if l and (mask is None or 3*i+p in mask):
                bot=max(bot,chain_min)
                checked+=reps[i][4]
                cnt+=1
            assert det*bot.denominator>=bot.numerator*s,(name,k,i,p)
            total+=reps[i][4]
            if name=='Gray':
                for key in (['rc'] if q else (['forest','uniformForest'] if t==1 else ['forest'])):
                    if key not in best or det*best[key][1]<s*best[key][0]:
                        best[key]=det,s,k,i,p,v
    assert total==mass*nt
    if name!='Gray':
        assert checked==sum(x['count'] for q,t in grid() if (x:=ch['by_t'].get(str(t))))
    print('CHAIN_OVERLAP',name,'points',nt,'evaluated',total,'certified_and_rechecked',checked,'representatives',cnt,flush=True)
    if name=='Gray':
        out={}
        for k,(a,b,i,u,v,law) in best.items():
            h=F(a,b);assert h==ratio(law)>0
            q,t=grid()[i]
            out[k]=dict(index=i,q=str(q),t=str(t),id=u,pairing=v,marks=quad(reps[u],v),value=str(h),decimal=scientific(h),scaled_Z00_Z10_Z01_Z11=law)
            print('GRAY_PARALLEL',k,i,q,t,scientific(h),flush=True)
        (R/'Gray.parallel_min.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
for name in ['Heawood','TutteCoxeter','Gray']:run(name)
