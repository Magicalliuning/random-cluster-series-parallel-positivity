"""Read a marked coefficient archive or a proved bound at a rational point.
Usage in WSL in this slot: python3 src/query.py TutteCoxeter 0 9 6 1 1/4 2
No binary floating point is used. Graph data and certificates are read-only."""
import sys,json,re
from fractions import Fraction as F
from pathlib import Path
from itertools import islice
from readlaw import grid,quad,laws,poly_eval,ratio
R=Path('results');D=Path('data')
sys.set_int_max_str_digits(100000)
if not __debug__:raise RuntimeError('assertions must remain enabled')
def row(path,k):
    with path.open() as f:return next(islice(f,k,k+1)).split()
def identify(g,marks):
    name=g['name'];n=g['n']
    if len(set(marks))!=4 or not all(0<=x<n for x in marks):raise ValueError('four distinct valid vertices are required')
    reps={tuple(map(int,s.split()[:4])):i for i,s in enumerate(open(D/f'{name}.reps'))}
    for s in open(D/f'{name}.aut'):
        p=list(map(int,s.split()))
        z=tuple(p[x] for x in marks);y=tuple(sorted(z))
        if y not in reps:continue
        i=reps[y];swap=y[0] not in z[:2]
        for j in range(3):
            v=quad(y,j)
            if set(v[:2])==set(z[2:] if swap else z[:2]):
                assert set(v[2:])==set(z[:2] if swap else z[2:])
                assert sorted(p)==list(range(n)) and sorted([sorted([p[a],p[b]]) for a,b in g['edges']])==g['edges']
                return i,j,swap,v,p
    raise ValueError('incomplete orbit data')
def bound(name,k,idx):
    tail=R/f'{name}.tail.exact';near=R/f'{name}.near.json';wit=R/f'{name}.witness'
    if k is None:return {}
    B={}
    path=R/f'{name}.forest_upper.json'
    if k==0 and path.exists():
        obj=json.loads(path.read_text())
        assert obj['gid']==k
        B['forest_chords']=F(obj['lower_at_gid0'])
    path=R/f'{name}.bands.json'
    if path.exists():
        vals=json.loads(path.read_text())['bounds']
        if str(k) in vals:B['cut_crossover']=F(vals[str(k)])
    path=R/f'{name}.wbands.json'
    if path.exists():
        vals=json.loads(path.read_text())['bounds']
        if str(k) in vals:B['continuous_cross_trees']=F(vals[str(k)])
    path=R/f'{name}.nucleus.json'
    if path.exists():
        vals=json.loads(path.read_text())['bounds']
        if str(k) in vals:B['rank_five_core']=F(vals[str(k)])
    if tail.exists():
        with tail.open() as f:
            next(f)
            for line in f:
                h,z=line.split()
                if int(h)==k:B['tail']=F(z)
    def hit(s):return (bytes.fromhex(s)[idx//8]>>(idx%8))&1
    path=R/f'{name}.chain.json'
    if path.exists():
        v=json.loads(path.read_text())
        if str(k) in v['bounds']:B['chain_filter']=F(v['bounds'][str(k)])
        if str(k) in v['partial']:
            count,val,t=v['partial'][str(k)]
            if hit(v['by_t'][t]['mask']):B['chain_filter']=F(val)
    if near.exists():
        v=json.loads(near.read_text())
        if str(k) in v['bounds']:B['pivot']=F(v['bounds'][str(k)])
        if str(k) in v['partial']:
            for line in open(R/f'{name}.near.partial'):
                h,count,s=line.split()
                if int(h)==k and hit(s):B['pivot']=F(v['partial'][h][1])
    if name in ('Gray','Foster','Tutte12Cage'):
        wit=R/f'{name}.joined'
        assert wit.is_file()
    if wit.exists():
        with wit.open() as f:
            unit,n,_,_=map(int,next(f).split())
            for line in f:
                h,_,_,v,s=line.split()
                if int(h)==k and hit(s):B['cross_tree']=F(int(v),unit)/(1+grid()[k][1])
    assert all(z>0 for z in B.values())
    return B
def query(name,marks,q,t):
    if not re.fullmatch(r'[A-Za-z0-9_]+',name) or not (0<=q<=1 and t>0):
        raise ValueError('require 0 <= q <= 1 and t > 0 and a listed name')
    g=json.loads((D/f'{name}.json').read_text());assert name==g['name']
    n,m=g['n'],g['m'];H=m-n+1
    i,p,sw,v,perm=identify(g,marks);idx=3*i+p
    h=grid();k=h.index((q,t)) if (q,t) in h else None
    out=dict(graph=name,marks=marks,q=str(q),t=str(t),gid=k,id=i,p=p,
             representative=v,swap_events=sw,permutation_to_rep=perm)
    a,b,c=[list(map(int,row(R/f'{name}.{e}',idx))) for e in ('low','high2','low2')]
    assert a[:5]==b[:5]==c[:5] and tuple(a[:4])==tuple(v)
    _,_,_,_,mul,d,L,T,geo,*_=a
    K,B,N1,N2,br=b[5:]
    out.update(d=d,L=L,T=T,shared_geodesic_pairs=geo,K=K,B=B,
               low_t_L_plus_one_cov_coeffs=[c[-2],c[-3]],
               high_u_K_plus_one_cov_coeffs=[0,N1-K*B-br,br])
    path=R/f'{name}.distance' if n<=36 else R/f'{name}.ears'
    if path.exists():
        with open(path) as f:
            next(f)
            for s in f:
                w=s.split()
                if (int(w[0]),int(w[1]))==(i,p):
                    assert list(map(int,w[2:6]))==[mul,d,L,geo]
                    out.update(D_d_coeffs=list(map(int,w[6].split(','))),cov_d_coeffs=list(map(int,w[7].split(','))))
                    break
            else:raise ValueError('series row not present')
    table=Path(f'laws/{name}.bin')
    law=None;direct=None
    if table.exists() and (R/f'{name}.minimum.json').exists():
        index=R/f'{name}.index'
        offsets=dict(tuple(map(int,s.split())) for s in open(index)) if index.exists() else None
        j,z,items=next(laws(table,{i},offsets=offsets));assert j==i
        law=items[p];out['source']='whole_law'
        out['F2_over_tau']=str(F(law[0][n-2,0],z[n-1,0]))
    if name=='Gray':
        from gray_boundary import read
        law=read()[0].get((i,p))
        if law:out['source']='Gray_parallel_law'
        if k is not None and (R/f'Gray.g{k}.events').exists():
            x,y,w,*direct=map(int,row(R/f'Gray.g{k}.events',idx+1))
            assert (x,y,w)==(i,p,mul)
            obj=json.loads((R/f'Gray.g{k}.json').read_text())
            den=obj['scale'];out['source']='Gray_direct'
    if law:
        denom=q.denominator**H*t.denominator**m
        z=[poly_eval(s,q,t,m,H) for s in law]
        if direct is not None:assert [a*den for a in z]==[b*denom for b in direct]
    elif direct is not None:
        z=direct;denom=den
    else:z=None
    bb=bound(name,k,idx)
    out['proved_lower_bounds']={s:str(v) for s,v in bb.items()}
    if z is not None:
        if sw:z[1],z[2]=z[2],z[1]
        assert min(z)>0
        C=ratio(z)
        if C<0:raise RuntimeError(('ALERT',name,marks,q,t,z,C))
        assert all(C>=x for x in bb.values())
        out.update(status='exact',Z00_Z10_Z01_Z11=[str(F(u,denom)) for u in z],
                   determinant=str(F(z[0]*z[3]-z[1]*z[2],denom**2)),covariance=str(C))
    else:
        bands=R/f'{name}.bands.json'
        out['status']='grid_bound' if bb else 'no_point_certificate_in_query'
        if bands.exists() and not bb:
            obj=json.loads(bands.read_text())
            z=q*t
            th=[obj['all_T']]+[v['T'] for v in obj['intervals'] if F(v['a'])<=z<=F(v['b'])]
            if z>=F(obj['split']):th.append(obj['high_T'])
            if not z:th.append(obj['forest_T'])
            wb=R/f'{name}.wbands.json'
            if wb.exists():
                wh=json.loads(wb.read_text())
                th.append(wh['all_T'])
                th.extend(v['T'] for v in wh['combined'] if F(v['a'])<=z<=F(v['b']))
            if t>=min(th):out.update(status='positive_by_continuous_band',sufficient_T=min(th))
        if out['status']=='no_point_certificate_in_query':
            upper=[]
            for label in ('chain','nucleus'):
                path=R/f'{name}.{label}.json'
                if path.exists():
                    meta=json.loads(path.read_text())
                    upper.append((F(meta['limit']),label))
            if upper and t<=max(upper)[0]:
                stop,method=max(upper)
                out.update(status='positive_by_low_interval',right_endpoint=str(stop),method=method)
    return out
def test(args):
    amount=0
    for name in args:
        f=R/f'{name}.minimum.json'
        if f.exists():records=list(json.loads(f.read_text())['minima'].values())
        elif name=='Gray':records=[json.loads(p.read_text()) for p in R.glob('Gray.g*.json')]
        else:
            k=next(s.split()[0] for s in list(open(R/f'{name}.tail.grid'))[1:] if s.strip())
            q,t=grid()[int(k)]
            item=query(name,(0,1,2,3),q,t)
            assert item['status']=='grid_bound';amount+=1;continue
        perm=None
        with open(D/f'{name}.aut') as f:
            for s in f:perm=list(map(int,s.split()))
        assert perm is not None
        for v in records:
            a,b,c,d=[perm[j] for j in v['marks']];q,t=F(v['q']),F(v['t'])
            r=query(name,(d,c,b,a),q,t)
            assert F(r['covariance'])==F(v.get('value',v.get('min_covariance')))
            u,x,y,z=v['scaled_Z00_Z10_Z01_Z11'];den=v.get('denominator_law',v.get('scale'))
            assert list(map(F,r['Z00_Z10_Z01_Z11']))==[F(w,den) for w in (u,y,x,z)]
            amount+=1
        print('READBACK',name,len(records),flush=True)
    print('QUERY_TEST exact_or_bound=',amount,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='--test':test(sys.argv[2:])
    else:
        if len(sys.argv)!=8:raise SystemExit('usage: query.py Graph a b c d q t')
        print(json.dumps(query(sys.argv[1],tuple(map(int,sys.argv[2:6])),F(sys.argv[6]),F(sys.argv[7])),indent=2))
