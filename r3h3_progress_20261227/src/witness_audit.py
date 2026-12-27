"""Read and independently validate the canonical-path certificates."""
from fractions import Fraction as F
from pathlib import Path
import json,sys,time
from readlaw import grid,laws
R=Path('results')
D=Path('data')
def decode(mask):
    bits=int.from_bytes(bytes.fromhex(mask),'little');v=set()
    while bits:
        b=bits&-bits;v.add(b.bit_length()-1);bits^=b
    return v
def load(name,tb,suffix='witness'):
    with open(R/f'{name}.{suffix}') as fp:
        unit,n,total,arms=map(int,next(fp).split())
        assert unit==1<<56
        weights=[int(w.split()[4]) for w in open(D/f'{name}.reps')]
        assert n==len(weights)*3 and total==sum(weights)*3
        assert arms==sum(1 for _ in open(R/f'{name}.arms'))
        answer={}
        for row in fp:
            v,c,p,a,s=row.split();v,c,p,a=map(int,(v,c,p,a))
            assert v not in answer and 0<=v<len(tb) and 0<p<=total and a>0
            sel=decode(s)
            assert len(sel)==c and max(sel)<n and p==sum(weights[i//3] for i in sel)
            bound=F(a,unit)/(1+tb[v][1])
            assert 0<bound<=F(1,4)
            answer[v]=(p,bound,sel if p<total else None)
        return answer
def audit(name,suffix='witness'):
    start=time.process_time();tb=grid()
    g=json.loads((D/f'{name}.json').read_text());n,m=g['n'],g['m'];H=m-n+1
    v=load(name,tb,suffix);full=sum(s is None for c,z,s in v.values());cells=sum(c for c,z,s in v.values())
    c0=0
    marked={}
    if name=='Gray':
        from gray_boundary import read
        marked={3*i+j:z for (i,j),z in read()[0].items()}
    elif n<=36:
        marked={3*i+j:w for i,_,p in laws(f'laws/{name}.bin') for j,w in enumerate(p)}
    if marked:
        for h,(c,target,sel) in v.items():
            q,t=tb[h];a,b=q.as_integer_ratio();u,w=t.as_integer_ratio()
            wt={(k,e):u**k*w**(m-k)*a**e*b**(H-e) for k in range(m+1) for e in range(H+1)}
            chosen=marked.keys() if sel is None else marked.keys()&sel
            for i in chosen:
                A,B,C,D0=(sum(wt[exp]*coeff for exp,coeff in s.items()) for s in marked[i])
                assert (A*D0-B*C)*target.denominator>=(A+B+C+D0)**2*target.numerator,(name,h,i)
                c0+=1
    if name=='Gray':
        for fn in R.glob('Gray.g*.json'):
            g1=json.loads(fn.read_text());k=g1['index']
            if k not in v:continue
            p,low,sel=v[k]
            for s in (R/f'Gray.g{k}.events').read_text().splitlines()[1:]:
                i,j,mul,A,B,C,D0=map(int,s.split())
                if sel is not None and 3*i+j not in sel:continue
                assert (A*D0-B*C)*low.denominator>=(A+B+C+D0)**2*low.numerator
                c0+=1
    if name in ['Gray','Foster','Harries','Tutte12Cage']:
        t0=json.loads((R/f'{name}.tail.json').read_text())
        tail={int(s.split()[0]) for s in (R/f'{name}.tail.grid').read_text().splitlines()[1:]}
        near=json.loads((R/f'{name}.near.json').read_text())
        baseline=set(map(int,near['bounds']))|tail
        if name=='Gray':baseline.update(json.loads(f.read_text())['index'] for f in R.glob('Gray.g*.json'))
        new=[str(tb[k][0])+'@'+str(tb[k][1]) for k,(c,z,sel) in v.items() if not sel and k not in baseline]
        print('NEW_FULL',name,len(new),' '.join(new),flush=True)
    print('WITNESS_CHECK',name,'full',full,'partial',len(v)-full,'cells',cells,'exact_checks',c0,'cpu',round(time.process_time()-start,2),flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:audit(name)
