"""Regression: run the four large-graph bounds on small 3-edge-connected
positive controls with full bivariate laws. Compare all endpoints at each
certified grid point, entirely in integers. Also test Gray overlap."""
if not __debug__:
    raise RuntimeError('assertions required')
from pathlib import Path
from fractions import Fraction as F
from readlaw import laws,grid,ratio,poly_eval,quad
from tailcert import go
from collections import Counter
import json,time,sys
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
R=Path('results')
def load(folder,name):
    c=_load_strict_json((folder/f'{name}.tail.json').read_text())
    assert type(c['total_points']) is int
    b={int(s.split()[0]):F(s.split()[1]) for s in list(open(folder/f'{name}.tail.exact'))[1:]}
    assert len(b)==c['total_points'] and min(b.values())==F(c['grid_min_lower'])>0
    assert set(b)==set().union(*(set(c[k]) for k in ('low_indices','high_indices','crossover_indices','bond_indices','resistance_indices','cluster_indices')))
    return c,b

def run(name,v0):
    start=time.process_time()
    dest=R/'controls'
    go(name,v0,dest)
    c,b=load(dest,name)
    Z=None;cells=[]
    reps=[tuple(map(int,r.split())) for r in open(f'data/{name}.reps')]
    for i,z,law in laws(f'laws/{name}.bin'):
        if Z is None:Z=z
        assert Z==z
        cells.extend((i,p,law[p]) for p in range(3))
    n=c['n'];m=c['m'];H=m-n+1
    assert sum(reps[i][-1] for i,p,w in cells)==c['paired']
    P=list(Z);lookup={u:i for i,u in enumerate(P)}
    def compact(row):return [(lookup[k],v) for k,v in row.items()]
    entries=[(i,j,tuple(compact(w) for w in y[1:])) for i,j,y in cells]
    tb=grid();minimum=None;best_ratio=None
    records=[]
    for h,bot in b.items():
        q,t=tb[h];a,bq=q.as_integer_ratio();x,y=t.as_integer_ratio()
        weights=[a**r*bq**(H-r)*x**k*y**(m-k) for k,r in P]
        total=sum(Z[u]*z for u,z in zip(P,weights))
        target=(bot.numerator*total*total+bot.denominator-1)//bot.denominator
        best=None
        for i,j,w in entries:
            v1,v2,v3=(sum(z*weights[k] for k,z in row) for row in w)
            v0c=total-v1-v2-v3
            det=v0c*v3-v1*v2
            assert det>=target>0,(name,h,i,j)
            if best is None or det<best[0]:best=(det,i,j)
        value=F(best[0],total*total)
        if minimum is None or value<minimum:minimum=value
        r=value/bot
        if best_ratio is None or r<best_ratio:best_ratio=r
        records.append((h,best[1],best[2],str(value)))
    assert F(c['grid_min_lower'])<=minimum<=F(c['grid_min_upper'])
    with open(dest/f'{name}.minima','w') as f:
        print('gid id pairing covariance',file=f)
        for w in records:print(*w,file=f)
    print('TAIL_CHECK',name,'points',len(b),'paired_cells',len(b)*c['paired'],'representative_cells',len(b)*len(entries),
          'lower_and_upper_verified=1 elapsed',round(time.process_time()-start,2),flush=True)

def gray():
    import gray_boundary
    d,b=load(R,'Gray')
    L,reps=gray_boundary.read()
    total={(k,h):v for k,h,v in gray_boundary.rows(R/'Gray.Z')}
    ordered=list(total)
    packed={key:[[(j,v[u]) for j,u in enumerate(ordered) if u in v] for v in w] for key,w in L.items()}
    tb=grid()
    tested=0;fail=[]
    for k,bot in b.items():
        q,t=tb[k]
        a,c=q.as_integer_ratio();x,y=t.as_integer_ratio()
        scale=[a**j*c**(28-j)*x**s*y**(81-s) for s,j in ordered]
        M=sum(z*total[u] for u,z in zip(ordered,scale))
        target=(bot.numerator*M*M+bot.denominator-1)//bot.denominator
        for (i,p),w in packed.items():
            vals=[sum(scale[j]*z for j,z in r) for r in w]
            assert sum(vals)==M
            if vals[0]*vals[3]-vals[1]*vals[2]<target:
                value=ratio(vals)
                fail.append(k)
                if len(fail)<=15:print('GRAY_BOUND_OUT_OF_RANGE',k,q,t,i,p,
                                    [tag for tag in ('low','high','crossover','bond','resistance','cluster') if k in d[tag+'_indices']],
                                    float(bot),float(value),float(bot/value),flush=True)
            tested+=reps[i][4]
    assert not fail,(len(fail),sorted(set(fail)))
    congruent=0
    for p in R.glob('Gray.g*.json'):
        obj=_load_gray_record(p.read_text())
        assert type(obj['index']) is int
        if obj['index'] in b:
            assert F(obj['min_covariance'])>=b[obj['index']]
            congruent+=1
    print('GRAY_LOWER_BOUND_CHECK exact_overlap_cells',tested,'full_mark_points_in_tail',congruent,flush=True)
if __name__=='__main__':
    for name in sys.argv[2:]:
        if name=='Gray':gray()
        else:run(name,int(sys.argv[1]))
