"""Combine the graph enumeration, orbit sizes, end checks and the
two independent integer verifiers. Requires the finished per-graph reports."""
from pathlib import Path
import json,sys,csv,math
from fractions import Fraction as F
from decimal import Decimal,localcontext
from report import tsv,table
from readlaw import grid,quad,ratio
if not __debug__:raise RuntimeError('assertions required')
R=Path('results');D=Path('data');L=Path('logs')
def js(p):return json.loads(p.read_text())
def sci(x):
    with localcontext() as ctx:
        ctx.prec=16
        return format(Decimal(x.numerator)/Decimal(x.denominator),'.15E')
def proofs(paths):
    records={}
    for path in paths:
        if not path.is_file():continue
        for line in path.open():
            if not line.startswith(('GMP_OK ','SYMMETRIC_OK ')):continue
            typ,name,*tokens=line.split()
            d={k:(v if k=='derivative' else int(v)) for k,v in (s.split('=') for s in tokens if not s.startswith('cpu='))}
            assert d['derivative']=='ok' and d['nonzero']>0 and d['weighted']>=d['nonzero']
            if name not in records:records[name]=[d,set()]
            assert d==records[name][0],(path,name)
            records[name][1].add(typ)
    return records
def run(final):
    full=[];families={};tbl=grid();assert len(tbl)==781
    graphsets={}
    for suffix,g,orders,expected in [('cages6_',6,[14,16,18,20,22],[1,1,3,10,28]),('cages',8,[30,32,34,36],[1,0,1,3])]:
        items=[]
        for n,num in zip(orders,expected,strict=True):
            v=js(R/f'{suffix}{n}.json')
            assert v['exhaustive'] and v['all_labelings']==v['explained']==sum(x['observed'] for x in v['classes'])
            assert len(v['classes'])==num
            cur=[a['name'] for a in v['classes']]
            assert len(set(cur))==num
            items.extend(cur)
            cnt=sum(len(list((D/f'{a}.reps').open())) for a in cur)
            t0=[js(D/f'{a}.json') for a in cur]
            assert all(s['n']==n and s['girth']==g for s in t0)
            p=3*math.comb(n,4)*num
            full.append(dict(min_girth=g,n=n,classes=num,labeled=v['all_labelings'],quad_reps=cnt,paired=p,
              double_diam=sum(s['double_diam'] for s in t0),cells=p*781,names=','.join(cur)))
        graphsets['exhaustive_g'+str(g)]=items
    assert len(set(graphsets['exhaustive_g8']+graphsets['exhaustive_g6']))==48
    records=proofs([L/'packed_first.log',L/'packed_g8.log',L/'packed_g6.log',L/'sym_all.log',L/'sym_control.log',L/'packed_mid.log',L/'packed_long.log',L/'packed_tail.log'])
    if final:
        cov=list(csv.DictReader(open(R/'coverage.tsv'),delimiter='\t'))
        small=[a['graph'] for a in cov if not a['alias_of'] and int(a['n'])<=36]
        assert len(small)==57
        graphsets['other']=sorted(set(small).difference(*graphsets.values()))
        graphsets['all']=small
        assert len(graphsets['other'])==9
        allc=set(small)|{'Rand8_30'}
        assert records.keys()==allc,(records.keys()^allc)
        tsv(R/'integer_verifiers.tsv',[dict(graph=a,**d,methods=','.join(sorted(keys))) for a,(d,keys) in sorted(records.items())])
    for family,names in graphsets.items():
        z={};worst={}
        for name in names:
            c=js(R/f'{name}.minimum.json');meta=js(D/f'{name}.json')
            assert c['points']==len(tbl) and c['paired_with_rawneg']==0
            amt=dict(laws=1,reps=c['reps'],paired=c['paired'],double_diam=meta['double_diam'],cells=c['paired']*len(tbl),
                     rc_cells=c['paired']*748,forest_cells=c['paired']*33)
            if name in records:
                d,keys=records[name]
                assert d['paired']==amt['paired'] and d['records']==amt['reps']*3 and d['exact_marginal_comparisons']+d['pair_orbits']==2*d['records']
                amt.update(verified_laws=1,nonzero=d['nonzero'],weighted_nonzero=d['weighted'],
                           gmp=int('GMP_OK' in keys),symmetric=int('SYMMETRIC_OK' in keys))
            for k,j in amt.items():z[k]=z.get(k,0)+j
            for mode,v in c['minima'].items():
                value=F(v['value']);assert value==ratio(v['scaled_Z00_Z10_Z01_Z11'])>0
                assert tbl[v['index']]==(F(v['q']),F(v['t']))
                if mode not in worst or value<F(worst[mode]['value']):
                    worst[mode]=dict(name=name,value=str(value),decimal=sci(value),marks=v['marks'],q=v['q'],t=v['t'],gid=v['index'])
        if final:assert z['verified_laws']==z['laws']
        families[family]=dict(**z,minima=worst,names=names)
        print('FAMILY',family,z,[(m,v['name'],v['decimal']) for m,v in worst.items()],flush=True)
    if final:
        q=js(R/'summary.json')['full']
        for key in ('cells','paired','double_diam','reps','rc_cells','forest_cells'):assert q[key]==families['all'][key]
    tag='' if final else '_checks'
    tsv(R/f'families{tag}.tsv',full)
    (R/f'families{tag}.json').write_text(json.dumps(families,indent=2,sort_keys=True)+'\n')
    (R/f'families{tag}.md').write_text(table('小阶完备性与配对计数','围长下限 点数 类数 标号补全 四点集代表 配对 双直径配对 网格配对项',
      [tuple(row.values())[:8] for row in full]))
if __name__=='__main__':run('--final' in sys.argv[1:])
