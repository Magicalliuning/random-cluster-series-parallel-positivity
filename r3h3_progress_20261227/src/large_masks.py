"""Independent bit-vector join by pairing including simultaneous diameter pairs."""
import csv,json,sys
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as F
from readlaw import grid,ratio
from report import tsv,table,sci
from gray_boundary import read,_load_gray_record
if not __debug__:raise RuntimeError('assertions required')
sys.set_int_max_str_digits(100000);csv.field_size_limit(10000000)
R=Path('results');D=Path('data');T=grid()
js=lambda p:json.loads(p.read_text())
def rt(f):
    with open(R/f) as stream:
        yield from csv.DictReader(stream,delimiter='\t')
def mask(s):
    return int.from_bytes(bytes.fromhex(s),'little')
def rows(f):
    return [tuple(map(int,s.split())) for s in open(f)]
V={r['graph']:r for r in rt('pair_audit.tsv')}
G={r['graph']:r for r in rt('coverage.tsv')}
S=js(R/'summary.json')
N=['Gray','Harries','Foster','Tutte12Cage']
old=defaultdict(dict)
for r in rt('grid_coverage.tsv'):
    name=r['graph']
    if name in N:
        k=int(r['gid']);h=r['method']
        assert h not in old[name,k]
        old[name,k][h]=(int(r['paired']),F(r['proved_lower']))
fullgray={v['index']:v for v in (_load_gray_record(p.read_text()) for p in R.glob('Gray.g*.json'))}
parallel=js(R/'Gray.parallel_min.json')
for v in parallel.values():assert ratio(v['scaled_Z00_Z10_Z01_Z11'])==F(v['value'])>0
records=[];overall=[];tot=Counter()
for name in N:
    g=js(D/f'{name}.json');qtot=g['quads'];row=G[name]
    marks=rows(D/f'{name}.reps');c=3*len(marks);allbits=(1<<c)-1
    W=[r[4] for r in marks for _ in range(3)]
    dominant=0
    for i,r in enumerate(rows(R/f'{name}.low')):
        if r[5]==2*g['diameter']:dominant|=1<<i
    def weight(bits):
        if bits==allbits:return qtot
        z=0;assert 0<=bits<=allbits
        while bits:
            low=bits&-bits;z+=W[low.bit_length()-1];bits^=low
        return z
    assert weight(dominant)==int(row['double_diam']) and sum(W)==qtot
    par=sum(1<<(3*i+j) for i,j in read()[0]) if name=='Gray' else 0
    if name=='Gray':assert weight(par)==1134
    whole=defaultdict(list)
    path=R/f'{name}.tail.exact'
    for line in path.read_text().splitlines()[1:]:
        j,s=line.split();whole[int(j)].append(F(s))
    for tag in ('bands','wbands','nucleus','chain','near'):
        obj=js(R/f'{name}.{tag}.json')
        for j,s in obj['bounds'].items():whole[int(j)].append(F(s))
    piv={}
    for s in open(R/f'{name}.near.partial'):
        j,v,h=s.split();bits=mask(h)
        assert weight(bits)==int(v)==obj['partial'][j][0]
        piv[int(j)]=bits,F(obj['partial'][j][1])
    wit={}
    wc='witness' if name=='Harries' else 'joined'
    with open(R/f'{name}.{wc}') as f:
        den,u,v,y=map(int,next(f).split())
        assert u==c and v==qtot
        for s in f:
            j,sz,vol,a,h=s.split();k=int(j);bits=mask(h)
            assert weight(bits)==int(vol) and bits.bit_count()==int(sz)
            wit[k]=bits,F(int(a),den)/(1+T[k][1])
    ch=js(R/f'{name}.chain.json');fil={}
    for j,(volume,a,t) in ch['partial'].items():
        bits=mask(ch['by_t'][t]['mask']);assert weight(bits)==volume and T[int(j)][1]==F(t)
        fil[int(j)]=bits,F(a)
    high=js(R/f'{name}.tail.json')
    fo=js(R/f'{name}.forest_upper.json')
    assert F(fo['upper'])>=F(fo['lower_at_gid0'])>0
    whole[fo['gid']].append(F(fo['lower_at_gid0']))
    C=Counter();mins={'rc':[],'forest':[]}
    for k,(q,t) in enumerate(T):
        methods=old[name,k];bounds=[]
        if k in whole or (name=='Gray' and k in fullgray):
            base=allbits
            if name=='Gray' and k in fullgray:
                low=F(fullgray[k]['min_covariance'])
                assert all(low>=u for u in whole[k])
            else:low=max(whole[k])
            assert len(methods)==1 and list(methods.values())==[(qtot,low)],(name,k)
            bounds.append(low)
        else:
            base=0;actual={}
            for d,source in ((piv,'pivot'),(wit,'witness'),(fil,'chain')):
                if k not in d:continue
                added,bound=d[k];unique=added&~(base|par)
                if unique:actual[source+'_partial_excluding_previous']=(weight(unique),bound)
                base|=added
            if base==allbits:
                assert len(methods)==1 and 'witness_union' in methods and methods['witness_union'][0]==qtot
                best=wit[k][1] if k in wit and wit[k][0]==allbits else min(d[k][1] for d in (piv,wit,fil) if k in d)
                assert methods['witness_union'][1]==best;bounds.append(best)
            else:
                assert methods==actual,(name,k,methods,actual)
                bounds.extend(val for _,val in actual.values())
        # Partial-method rows always exclude all parallel marks, even those
        # already certified in their raw masks. Attribute this disjoint block
        # to the parallel table on every non-full point, matching the ledger.
        extra=0 if base==allbits else weight(par)
        if extra:bounds.append(F(parallel['rc' if q else 'forest']['value']))
        used=base|par
        count=weight(used);dd=weight(used&dominant)
        if t>=10**6:assert used==allbits,(name,k,q,t,qtot-count)
        assert count==sum(v[0] for v in methods.values())+extra,(name,k,count,methods,extra)
        assert weight(base)+weight(par&~base)==count
        assert (count==0)==(not bounds)
        if bounds:
            assert min(bounds)>0
            mins['rc' if q else 'forest'].append((min(bounds),k))
        C['covered']+=count;C['both_diameter']+=dd;C['full']+=int(used==allbits)
        C['rc' if q else 'forest']+=count
        C['any']+=int(bool(count))
        records.append(dict(graph=name,gid=k,q=str(q),t=str(t),paired=qtot,covered=count,unknown=qtot-count,
                         both_diameter=int(row['double_diam']),both_covered=dd,parallel_extra=extra,
                         covered_lower=str(min(bounds)) if bounds else '',
                         methods=','.join(list(methods)+(['Gray_parallel'] if extra else []))))
    assert C['covered']==int(V[name]['covered']) and C['full']==int(row['points'])
    for key,h in C.items():tot[key]+=h
    item=dict(graph=name,**C)
    for mode,value in mins.items():
        b,k=min(value);cap=F(high['grid_min_upper']) if mode=='rc' else F(fo['upper'])
        assert 0<b<=cap
        item[mode+'_lower']=str(b);item[mode+'_lower_gid']=k;item[mode+'_upper']=str(cap)
        item[mode+'_lower_dec']=sci(b,14,-1);item[mode+'_upper_dec']=sci(cap,14,1)
    overall.append(item)
    print('MASKS',name,dict(C),*(item[key+'_lower_dec']+'..'+item[key+'_upper_dec'] for key in ('rc','forest')),flush=True)
family=js(R/'families.json')['all']
assert family['cells']+tot['covered']==S['all_covered_cells']
tot['both_diameter']+=family['double_diam']*len(T)
tot['covered']+=family['cells'];tot['rc']+=family['rc_cells'];tot['forest']+=family['forest_cells']
tot['total']=S['total']['paired']*len(T)
tot['both_total']=S['total']['double_diam']*len(T)
tot['unknown']=tot['total']-tot['covered'];tot['both_unknown']=tot['both_total']-tot['both_diameter']
assert tot['rc']+tot['forest']==tot['covered']
tsv(R/'large_grid.tsv',records)
tsv(R/'large_totals.tsv',overall)
p=dict(graphs=overall,totals={k:v for k,v in tot.items() if k not in ('full','any')})
for mode in ('rc','forest'):
    a=F(family['minima'][mode]['value'])
    b=min([a]+[F(r[mode+'_lower']) for r in overall])
    u=min([a]+[F(r[mode+'_upper']) for r in overall])
    p[mode]=dict(lower=str(b),upper=str(u),lower_dec=sci(b,14,-1),upper_dec=sci(u,14,1))
(R/'checked_minima.json').write_text(json.dumps(p,sort_keys=True,indent=2)+'\n')
print('MASKS_OK',p['totals'],flush=True)
