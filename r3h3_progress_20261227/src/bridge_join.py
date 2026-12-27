"""Combine extended edge-transitive path certificates with the validated Foster residuals."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from bridge_table import names,validate
from witness_audit import load,audit
from readlaw import grid
if not __debug__:raise RuntimeError('assertions required')
R=Path('results');D=Path('data');T=grid()
def join(n):
    validate(n)
    base=load(n,T);ext=load(n,T,'bridge')
    wit=R/f'{n}.witness';bridge=R/f'{n}.bridge'
    header=wit.open().readline()
    assert bridge.open().readline()==header
    unit,count,total,_=map(int,header.split())
    assert unit==2**56
    weight=[int(s.split()[4]) for s in open(D/f'{n}.reps') for _ in range(3)]
    allset=set(range(count));assert len(weight)==count
    def idx(s):return allset if s is None else s
    for k,(c,z,s) in base.items():
        assert k in ext and idx(s)<=idx(ext[k][2])
    residual={}
    if n=='Foster':
        for v in json.loads((R/'Foster.residual.json').read_text()):
            k=v['gid'];j=v['index'];q,t=T[k]
            assert q==F(v['q']) and t==F(v['t']) and weight[j]==v['weight']
            cost=F(v['cost'])
            u=F(sum(v['orientation_units']),v['unit'])
            margin=(u-cost)/t
            assert margin==F(v['lower'])>0
            assert j not in idx(base[k][2])
            residual[k,j]=margin
        assert len(residual)==5
    added=0
    with (R/f'{n}.joined').open('w') as out:
        out.write(header)
        for k,(c,z,s) in sorted(ext.items()):
            b=set(idx(s))
            for (h,j),v in residual.items():
                if h==k and j not in b:
                    b.add(j);z=min(z,v);added+=weight[j]
            a=z*(1+T[k][1])*unit;units=a.numerator//a.denominator
            assert 0<units<=unit and F(units,unit)/(1+T[k][1])<=z
            bits=sum(1<<i for i in b).to_bytes((count+7)//8,'little').hex()
            print(k,len(b),sum(weight[i] for i in b),units,bits,file=out)
    final=load(n,T,'joined')
    if n=='Foster':assert all(final[k][0]==total for k in (146,149,150))
    print('JOIN_OK',n,'before',sum(e[0] for e in base.values()),'after',sum(e[0] for e in final.values()),'supplement',added,flush=True)
if __name__=='__main__':
    for n in names:join(n)
    for n in names:audit(n,'joined')
