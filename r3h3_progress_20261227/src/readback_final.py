"""Read-only cross-check of the published tables, document references and point counts."""
import json,sys,re,csv
from pathlib import Path
from fractions import Fraction as F
from math import comb
from readlaw import grid
if not __debug__:raise RuntimeError("assertions required")
sys.set_int_max_str_digits(100000);csv.field_size_limit(10**7)
def read(s):return json.loads(Path('results',s+'.json').read_text())
def rows(s):
    with open('results/'+s+'.tsv') as f:return list(csv.DictReader(f,delimiter='\t'))
def cfg(p):return (int(p['q']!='0'),int(p['covered']))
def fmt(u):return format(int(u),',')
S=read('summary');M=read('checked_minima');L=M['totals']
doc=Path('RESULT.md').read_text()
def appear(n):assert fmt(n) in doc,n
for k in ('covered','total','rc','forest','unknown','both_diameter','both_total'):appear(L[k])
for k in ('binary128_complete','binary128_representative_total','reps','paired'):appear(S['full'][k])
for k in ('double_diam','paired','reps'):appear(S['total'][k])
for k in ('geo_shared','cov_d_neg','cov_d_mixed','cov_d_q0_neg','cov_d_neg_without_geo','L_eq_d','L_gt_d','L_lt_d','L_lt_d_without_geo','D_d_pos'):appear(S['series'][k])
for u in ('rc','forest'):
    l,h=M[u]['lower_dec'],M[u]['upper_dec']
    assert l.split('E')[0] in doc and h.split('E')[0] in doc
    assert F(l)<=F(M[u]['lower'])<=F(M[u]['upper'])<=F(h)
G={u['graph']:u for u in rows('pair_audit')}
assert len(G)==61 and sum(int(z['covered']) for z in G.values())==L['covered']
T=grid();assert len(T)==len(set(T))==781
for g,u in G.items():
    assert 3*comb(int(u['n']),4)==int(u['paired'])
    assert len(T)*int(u['paired'])==int(u['open_cells'])+int(u['covered'])
raw=rows('integer_verifiers');assert len(raw)==58
V=[u for u in raw if u['graph']!='Rand8_30'];assert len(V)==57
for field in ('records','paired','nonzero','weighted','largest'):
    assert len({x[field] for x in raw if x['graph'] in ('Rand8_30','TutteCoxeter')})==1
assert sum('GMP_OK' in u['methods'] for u in V)==53 and all('SYMMETRIC_OK' in u['methods'] for u in V)
for k in ('nonzero','weighted'):appear(sum(int(x[k]) for x in V))
A=rows('large_grid');assert len(A)==4*len(T)
ls={u['graph']:u for u in rows('coverage')}
for v in M['graphs']:
    g=v['graph'];sub=[x for x in A if x['graph']==g]
    assert len(sub)==len(T) and len({r['gid'] for r in sub})==len(T)
    for x in sub:
        q,t=T[int(x['gid'])];assert (F(x['q']),F(x['t']))==(q,t)
        assert int(x['covered'])+int(x['unknown'])==int(x['paired'])==int(G[g]['paired'])
        if t>=10**6:assert int(x['unknown'])==0
        if int(x['covered']):assert F(x['covered_lower'])>0
    for k in ('rc','forest','both_diameter'):appear(v[k])
    assert sum(int(r['both_covered']) for r in sub)==v['both_diameter']
    for key,flag in [('rc',1),('forest',0)]:
        assert sum(cfg(x)[1] for x in sub if cfg(x)[0]==flag)==v[key]
        assert sum(not int(x['unknown']) for x in sub if cfg(x)[0]==flag)==int(ls[g][key+'_points'])
    assert v['covered']==int(G[g]['covered'])
for r in rows('regimes'):
    if r['graph']=='ALL_UNIQUE':
        assert '| '+' | '.join(fmt(r[k]) for k in ('points','all_paired_points','cells','unresolved'))+' |' in doc,r
assert sum(int(a['cells']) for a in rows('method_cells'))==L['covered']
for r in read('families')['all']['minima'].values():
    assert r['decimal'].split('E')[0] in doc
assert len(list(Path('results').glob('Gray.g*.events')))==18
assert sum(1 for s in open('logs/gray_overlap_final.log') if 'identical parallel laws 15' in s)==18
assert read('query_Foster_residual')['status']=='grid_bound'
for name in ('query_Gray','query_Rand6_24'):assert read(name)['status']=='exact'
print('PUBLIC_TABLES_OK',len(G),len(T),len(A),L['covered'],L['unknown'])
# Verify the later signs and every stored q=0 extreme by independent series division.
for label in ('cov_d','cov_L1','cov_high1'):
    counts=[S['series'][label+'_'+tag] for tag in ('pos','neg','zero','mixed')]
    assert sum(counts)==S['total']['paired'] and '| '+' | '.join(map(fmt,counts))+' |' in doc
r0=rows('q_zero');qdoc=Path('FOREST_RESPONSE.md').read_text()
assert len(r0)==21
for t in ('1/10','1','10'):
    sub=[r for r in r0 if r['t']==t]
    assert len(sub)==7
    assert all(int(x['constant_positive'])==int(x['paired']) and x['linear_zero']==x['quadratic_zero']=='0' for x in sub)
    w=[sum(int(x[k]) for x in sub) for k in ('constant_positive','linear_positive','linear_negative','quadratic_positive','quadratic_negative')]
    assert '| $'+t+'$ | '+' | '.join(map(fmt,w))+' |' in qdoc
    assert w[0]==147405 and w[2]==(147405 if t=='10' else 0)
    assert w[4]==(882 if t=='10' else 0)
qq=read('q_zero');assert len(qq)==42
for v in qq:
    C=v['layers'];B=list(map(sum,C))
    def prob(i):
        # Series coefficients of a normalized marginal, using integer data.
        seq=[sum(u[j] for j in i) for u in C]
        out=[]
        for j in range(3):
            out.append((F(seq[j])-sum(out[h]*B[j-h] for h in range(j)))/B[0])
        return out
    x=prob((1,3));y=prob((2,3));both=prob((3,))
    res=[both[j]-sum(x[h]*y[j-h] for h in range(j+1)) for j in range(3)]
    assert res==list(map(F,v['q_coefficients']))
    assert res[0]>0 and (res[1]<0)==(v['t']=='10')
print('Q_SLOPES_OK',len(r0),len(qq))
seen=set()
for filename in sys.argv[1:] or ['RESULT.md','REPLAY.md']:
    # Exclude inline and display math, e.g. [t^k](1+t) is a coefficient.
    source=re.sub(r'\$\$.*?\$\$|\$[^$\n]*\$', '',Path(filename).read_text(),flags=re.S)
    for ref in re.findall(r'\[[^\]\n]*\]\(([^()\n]+)\)',source):
        if '://' in ref or ref.startswith('#'):continue
        s=ref.split('#')[0]
        if s=='SHA256SUMS':continue
        p=(Path(filename).parent/s).resolve()
        assert p.is_relative_to(Path.cwd()) and p.exists(),(filename,ref)
        seen.add(s)
print('LOCAL_TARGETS_OK',len(seen))
