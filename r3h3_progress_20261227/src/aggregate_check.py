"""Independent final accounting. No results are extrapolated to uncovered cells."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
from math import comb,isqrt
from fractions import Fraction as F
import csv,json,sys
from readlaw import grid,ratio
if not __debug__:raise RuntimeError("assertions required")
sys.set_int_max_str_digits(100000)
D=Path('data');R=Path('results')
def rows(path):
    with path.open() as inp:yield from csv.DictReader(inp,delimiter='\t')
def js(p):return json.loads(p.read_text())
def tab(path,A):
    with path.open('w') as f:
        w=csv.DictWriter(f,A[0].keys(),delimiter='\t',lineterminator='\n')
        w.writeheader();w.writerows(A)
T=grid()
assert len(T)==len(set(T))==781
base={t for q,t in T if not q};assert len(base)==33
qs={q for q,t in T};assert len(qs)==20
windows={x:set() for x in ('grid','forest','unit_forest','small_q','sqrt_window','qt_1_2','large_t','near_one')}
for i,(q,t) in enumerate(T):
    r=F(isqrt((10**18*q.denominator)//q.numerator),10**9) if q else 0
    mode={'grid':True,'forest':not q,'unit_forest':not q and t==1,'small_q':0<q<=F(1,10000),
          'sqrt_window':bool(q and t in {r*s for s in [F(4,5),1,F(5,4)]}),
          'qt_1_2':q*t in [1,F(5,4),F(3,2),F(7,4),2],
          'large_t':t>=10**6,'near_one':q>=F(999,1000)}
    assert t in base or mode['sqrt_window'] or mode['qt_1_2']
    for k,b in mode.items():
        if b:windows[k].add(i)
assert len(windows['sqrt_window'])==19*3 and len(windows['qt_1_2'])==19*5
G={r['graph']:r for r in rows(R/'coverage.tsv')}
S={r['graph']:r for r in rows(R/'series.tsv')}
summary=js(R/'summary.json')
names=[x for x in G if not G[x]['alias_of']]
assert len(G)==len(S)==62 and set(G)==set(S) and len(names)==61
large={'Gray','Foster','Harries','Tutte12Cage'}
au={}
for name in G:
    g=js(D/f'{name}.json')
    n=g['n'];m=3*n//2
    assert n!=12 and n==int(G[name]['n']) and g['name']==name and 3*comb(n,4)==int(S[name]['paired'])
    with open(D/f'{name}.in') as f:
        assert list(map(int,next(f).split()))==[n,m]
        assert [list(map(int,line.split())) for line in f]==g['edges']
    au[name]=sum(1 for s in open(D/f'{name}.aut') if s.strip())
    assert au[name]>0
    r=S[name]
    for k in ('cov_d','D_d','cov_L1','cov_high1'):
        assert sum(int(r[k+'_'+s]) for s in ('pos','zero','neg','mixed','touch'))==g['quads']
    assert sum(int(r['L_'+s+'_d']) for s in ('gt','lt','eq'))==g['quads']
    assert int(r['L_min'])>0 and int(r['T_min'])>0 and int(r['K_min'])>0 and int(r['B_min'])>0
    assert int(r['D_d_pos'])+int(r['L_gt_d'])==g['quads']
    if name in large:
        assert int(G[name]['n'])>36 and F(G[name]['nucleus_t'])>=F(1,10)
        assert F(G[name]['nucleus_at_tenth'])>0
        assert int(G[name]['direct_count'])==(len(list(R.glob('Gray.g*.events'))) if name=='Gray' else 0)
    else:
        data=js(R/f'{name}.minimum.json')
        for mode,v in data['minima'].items():
            assert F(v['value'])==ratio(v['scaled_Z00_Z10_Z01_Z11'])>0
            assert (F(v['q']),F(v['t']))==T[v['index']]
        assert int(G[name]['points'])==781
        assert (R/f'{name}.bad').stat().st_size==0
families=js(R/'families.json')
for a,b in combinations(names,2):
    if (G[a]['n'],G[a]['girth'])!=(G[b]['n'],G[b]['girth']):continue
    if any({a,b}<=set(families[c]['names']) for c in ('exhaustive_g6','exhaustive_g8')):continue
    assert au[a]!=au[b],(a,b,au[a])
assert G['Rand8_30']['alias_of']=='TutteCoxeter'
full=defaultdict(set);partial=Counter();mb=defaultdict(Counter);fl=defaultdict(dict)
points=Counter()
seen=set();mt=Counter()
for r in rows(R/'grid_coverage.tsv'):
    name=r['graph'];i=int(r['gid']);w=int(r['paired']);h=r['method']
    assert (F(r['q']),F(r['t']))==T[i] and w>0
    assert (name,i,h) not in seen;seen.add((name,i,h))
    if name not in names:continue
    if name in large:assert 0<F(r['proved_lower'])<=F(1,4)
    if 'partial' in h:partial[name,i]+=w
    else:
        assert i not in full[name] and w==int(G[name]['paired'])
        full[name].add(i)
        if name in large:fl[name][i]=F(r['proved_lower'])
    points[name,i]+=w;mt[h]+=w
    mb[name][h]+=w
for i in range(len(T)):
    if i not in full['Gray']:
        points['Gray',i]+=1134;mt['Gray_parallel_additional']+=1134
group=Counter();audit=[];regimes=[];methods=[];ext=[]
for name in names:
    r=G[name];paired=int(r['paired']);z=S[name];k=len(full[name])
    assert k==int(r['points']) and sum(bool(T[i][0]) for i in full[name])==int(r['rc_points'])
    for i in range(len(T)):
        assert 0<=points[name,i]<=paired
        if i in full[name]:assert not partial[name,i]
    tot=sum(points[name,i] for i in range(len(T)))
    if name in large:
        assert sum(partial[name,i] for i in range(len(T)))==int(r['partial_cells'])
        assert min(v for i,v in fl[name].items() if T[i][0])==F(r['rc_min_lower'])>0
        assert min(v for i,v in fl[name].items() if not T[i][0])==F(r['forest_min_lower'])>0
        assert F(r['rc_min_lower'])<=F(r['rc_min_upper'])
    audit.append(dict(graph=name,n=r['n'],girth=r['girth'],automorphisms=au[name],paired=paired,paired_both_diameter=z['double_diam'],
        all_mark_grid_points=k,all_mark_cells=paired*k,covered=tot,open_cells=paired*len(T)-tot,
        raw_positive_at_d=z['D_d_pos'],raw_zero_at_d=z['D_d_zero'],cov_negative_at_d=z['cov_d_neg'],
        depends_on_q_at_d=z['cov_d_depends_q'],changes_sign_at_d=z['cov_d_mixed'],
        negative_without_shared_geodesic=z['cov_d_neg_without_geo']))
    for mode,I in windows.items():
        volume=sum(points[name,i] for i in I)
        regimes.append(dict(graph=name,regime=mode,points=len(I),all_paired_points=len(I&full[name]),
                      cells=volume,unresolved=paired*len(I)-volume))
    group['paired']+=paired;group['total']+=tot;group['open']+=paired*len(T)-tot
    group['core_extra']+=int(r.get('nucleus_extra_full') or 0)*paired
    for m,v in mb[name].items():methods.append(dict(graph=name,method=m,cells=v))
assert group['paired']==43723533==summary['total']['paired']
assert group['total']==sum(mt.values())==summary['all_covered_cells']
assert group['open']+group['total']==len(T)*group['paired']
for k in ('paired','double_diam','cells','reps'):assert summary['full'][k]==families['all'][k]
for k in summary['series']:
    assert sum(int(S[n][k]) for n in names)==summary['series'][k]
for mode in windows:
    r=[a for a in regimes if a['regime']==mode]
    regimes.append(dict(graph='ALL_UNIQUE',regime=mode,points=len(windows[mode]),all_paired_points=len(set.intersection(windows[mode],*(full[n] for n in names))),
          cells=sum(a['cells'] for a in r),unresolved=sum(a['unresolved'] for a in r)))
assert next(a for a in regimes if a['graph']=='ALL_UNIQUE' and a['regime']=='large_t')['unresolved']==0
tab(R/'pair_audit.tsv',audit);tab(R/'regimes.tsv',regimes)
tab(R/'method_cells.tsv',[dict(method=k,cells=w) for k,w in sorted(mt.items())])
# A fixed later Taylor coefficient that goes negative is not a witness.
with open(R/'Rand6_24.low') as f:
    idx,l=next((i,list(map(int,s.split()))) for i,s in enumerate(f) if s.startswith('3 23 13 5 '))
with open(R/'Rand6_24.distance') as f:
    next(f)
    r=next(s for i,s in enumerate(f) if i==idx).split()
assert l[5:8]==[10,7,2] and r[6:8]==['115784,9','-4,9']
print('LATER_COEFFICIENT_OK',idx,*r[:9],flush=True)
print('AGGREGATE_OK',dict(group),'methods',dict(mt),'all_automorphism_counts_crosschecked',len(au),flush=True)
