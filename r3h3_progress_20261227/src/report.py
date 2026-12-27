"""Recount cells and extrema from the isolated run. Requires no Python packages."""
import csv, json, sys, math
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from readlaw import grid,ratio,quad
R=Path('results')
D=Path('data')
sys.set_int_max_str_digits(100000)
tb=grid()
def js(f):return json.loads(f.read_text())
def sci(x,digits=9,side=None):
    if x is None:return '—'
    x=F(x)
    with localcontext() as ctx:
        ctx.prec=digits
        if side:ctx.rounding=ROUND_FLOOR if side<0 else ROUND_CEILING
        y=Decimal(x.numerator)/Decimal(x.denominator)
        return format(y,'E')
def rows(f):
    with f.open() as st:
        for s in st:yield tuple(map(int,s.split()))
def numbered(n):return f'{n:,}'
def span(s,a):return str(s[a+'_min'])+'–'+str(s[a+'_max'])
def cell(v):
    if type(v)==int:return numbered(v)
    return str(v)
def table(title,head,values):
    head=head.split()
    s=['### '+title,'','| '+' | '.join(head)+' |','|:---|'+'---:|'*(len(head)-1)]
    for row in values:
        assert len(row)==len(head),row
        s.append('| '+' | '.join(map(cell,row))+' |')
    return '\n'.join(s)+'\n\n'
def tsv(path,records):
    keys=list(dict.fromkeys(k for row in records for k in row))
    with path.open('w') as st:
        w=csv.DictWriter(st,fieldnames=keys,delimiter='\t',lineterminator='\n')
        w.writeheader();w.writerows(records)
def check_law(v):
    z=v['scaled_Z00_Z10_Z01_Z11']
    assert min(z)>0 and F(v.get('value',v.get('min_covariance')))==ratio(z)>0
    assert tb[v['index']]==(F(v['q']),F(v['t']))
def summarize(s,gray,points):
    name=s['graph'];g=js(D/f'{name}.json');path=R/f'{name}.minimum.json'
    n=s['n'];total=s['paired'];r=s['reps'];rc_ids=set();f_ids=set();add_ids=set()
    assert g['quads']==total==3*math.comb(n,4)
    assert s['L_min']>0 and s['T_min']>0 and s['B_min']>0 and s['K_min']>0
    assert s['D_d_neg']==s['D_d_mixed']==s['D_d_touch']==0
    assert s['D_d_pos']==s['L_lt_d']+s['L_eq_d']
    count=0;fr=None
    for a,b,c,d,mul,dx,dy,arm,u,v in rows(R/f'{name}.forest'):
        assert u>0 and v>0 and arm>0
        count+=mul
        if fr is None or u*fr.denominator<v*fr.numerator:fr=F(u,v)
    assert count==total
    result={k:s[k] for k in ('graph','n','girth','diameter','reps','paired','double_diam','L_min','L_max','K_min','K_max','T_min','T_max','B_min','B_max')}
    result.update(alias_of='TutteCoxeter' if name=='Rand8_30' else '',forest_F2_over_tau_lower=fr)
    assert name=='Rand8_30' or g['girth']>=6
    if path.exists():
        c=js(path)
        assert c['paired_with_rawneg']==0 and c['points']==len(tb) and c['paired']==total
        assert c['reps']==r and n<=36
        f_min=None;paired=0
        with (R/f'{name}.cert').open() as fp:
            head=next(fp).split()
            for row in fp:
                vals=list(map(int,row.split()[:15]))
                assert min(vals[11:])>0 and not any(vals[7:11])
                a=F(vals[12],vals[11])
                if f_min is None or a<f_min:f_min=a
                paired+=vals[2]
        assert paired==total and f_min>=fr
        rc,forest,tf=[c['minima'][i] for i in ('rc','forest','uniformForest')]
        for v in (rc,forest,tf):check_law(v)
        assert tf['q']=='0' and tf['t']=='1'
        rc_lo=rc_hi=F(rc['value']);f_lo=f_hi=F(forest['value'])
        assert f_lo<=F(tf['value'])
        ids=set(range(len(tb)));exact=set(ids)
        result.update(method='whole polynomial',width=c['width'],peak=c['peak'],tau=c['tree_count'],
             forests_t1=c['forest_count'],forest_F2_over_tau_min=f_min,
             rc_min_gid=rc['index'],rc_min_marks=','.join(map(str,rc['marks'])),
             f_min_gid=forest['index'],f_min_marks=','.join(map(str,forest['marks'])),forest_at_one_min=tf['value'])
        tpath=R/f'{name}.checks'
        full=3*r*len(tb)
        if tpath.exists():
            lines=list(rows(tpath));assert len(lines)==len(tb)
            scans=sum(row[-1] for row in lines);assert 0<scans<=full
            result['binary128_complete']=scans;result['binary128_mode']='bound and probe'
        else:
            assert (R/f'{name}.min').exists()
            result['binary128_complete']=full;result['binary128_mode']='direct'
        result['binary128_representative_total']=full
        rc_lower={}
    else:
        assert n>36
        c=js(R/f'{name}.tail.json')
        with (R/f'{name}.tail.exact').open() as inp:
            next(inp)
            b={int(k):F(v) for k,v in (line.split() for line in inp)}
        assert len(b)==c['total_points'] and F(c['grid_min_lower'])==min(b.values())>0
        assert sum(bool(tb[k][0]) for k in b)==c['rc_points']
        tags=['low','high','crossover','bond','cluster','resistance']
        ids=set(b);exact=set();partial_cells=0;partial_points=0;near_ids=set()
        assert set(b)==set().union(*(c[i+'_indices'] for i in tags))
        assert c['upper_at']['gid'] in b and tb[c['upper_at']['gid']][0]>0
        rc_hi=F(c['grid_min_upper'])
        pn=R/f'{name}.near.json'
        if pn.exists():
            nc=js(pn)
            assert nc['paired']==total
            for h,lower in nc['bounds'].items():
                k=int(h)
                assert tb[k][0] and F(lower)>0
                if k not in b:near_ids.add(k)
                b[k]=max(b.get(k,F(0)),F(lower));ids.add(k)
            for j,z in enumerate(('1/2..2','1/10..10','1/100..20000')):
                assert nc['intervals'][z]
                result['near_d'+str(j)]=nc['intervals'][z]['d']
            assert c['low_exact_power']<=2 and c['high_exact_power']<=4
        elif not s.get('_allow_incomplete'):
            raise AssertionError(('missing pivot table for',name))
        bands=js(R/f'{name}.bands.json')
        assert bands['paired']==total and bands['name']==name
        band_ids=set()
        for h,lb in bands['bounds'].items():
            k=int(h);assert 0<F(lb)<=F(1,4)
            if k not in ids:band_ids.add(k)
            ids.add(k);b[k]=max(b.get(k,F(0)),F(lb))
        result['band_extra_full']=len(band_ids)
        for key in ('forest_T','small_T','sqrt_max_q','critical_T','critical_max_q','all_T','split'):
            result[key]=bands[key]
        wb=js(R/f'{name}.wbands.json')
        assert wb['total']==total and wb['name']==name
        for h,lb in wb['bounds'].items():
            k=int(h);assert 0<F(lb)<=F(1,4)
            if k not in ids:band_ids.add(k)
            ids.add(k);b[k]=max(b.get(k,F(0)),F(lb))
        result['continuous_witness_extra_full']=len(band_ids)-result['band_extra_full']
        result['band_extra_full']=len(band_ids)
        assert wb['critical_T']<=result['critical_T'] and wb['all_T']<=result['all_T']
        for key in ('critical_T','critical_max_q','all_T','split'):
            result[key]=wb[key]
        core=js(R/f'{name}.nucleus.json')
        assert core['name']==name and core['paired']==total and F(core['limit'])>=F(1,10)
        nucleus_ids=set()
        for h,lb in core['bounds'].items():
            k=int(h);assert 0<F(lb)<=F(1,4) and tb[k][1]<=F(core['limit'])
            if k not in ids:nucleus_ids.add(k)
            ids.add(k);b[k]=max(b.get(k,F(0)),F(lb))
        result.update(nucleus_extra_full=len(nucleus_ids),nucleus_t=core['limit'],
                      nucleus_at_tenth=F(core['one_tenth']['lower']),nucleus_width=core['active'])
        chain=js(R/f'{name}.chain.json')
        assert chain['paired']==total and chain['name']==name
        chain_ids=set()
        for h,lb in chain['bounds'].items():
            k=int(h);assert 0<F(lb)<=F(1,4) and tb[k][1]<=F(chain['limit'])
            if k not in ids:chain_ids.add(k)
            ids.add(k);b[k]=max(b.get(k,F(0)),F(lb))
        result.update(chain_extra_full=len(chain_ids),chain_t=chain['limit'],chain_J=chain['J'],
                      low_limit=max(F(chain['limit']),F(core['limit'])),low_tenth=max(F(core['one_tenth']['lower']),F(chain['by_t']['1/10']['minimum'])))
        upper=js(R/f'{name}.forest_upper.json')
        assert tb[upper['gid']]==(0,F(1,10000)) and upper['gid']==0 and F(upper['upper'])>=F(upper['lower_at_gid0'])>0
        b[0]=max(b[0],F(upper['lower_at_gid0']))
        for v in (gray if name=='Gray' else []):
            check_law(v)
            assert v['count']==total
            k=v['index'];v0=F(v['min_covariance'])
            if k in b:assert b[k]<=v0
            else:add_ids.add(k)
            assert k not in exact
            exact.add(k);b[k]=v0;ids.add(k)
            if v['q']=='0' and v['t']=='1':
                result.update(forest_at_one_min=v['min_covariance'],forests_t1=v['scaled_Z'])
        extra_full=set();witness_partial=0;pivot_partial=0;chain_partial=0;combinations=0
        if pn.exists():
            from witness_audit import load as read_witness,decode
            marks=list(rows(D/f'{name}.reps'))
            skip=set()
            if name=='Gray':
                from gray_boundary import read
                skip={3*i+j for i,j in read()[0]}
                assert sum(marks[i//3][4] for i in skip)==1134
            def mass(mask):return sum(marks[i//3][4] for i in mask)
            phases={}
            for line in open(R/f'{name}.near.partial'):
                h,amount,hexdata=line.split()
                k=int(h);amount=int(amount)
                assert k not in phases
                cnt,lower=nc['partial'][h]
                assert cnt==amount and 0<F(lower)<=F(1,4)
                selected=decode(hexdata)
                assert max(selected)<r*3 and amount==mass(selected)
                phases[k]=(F(lower),selected)
            assert len(phases)==len(nc['partial'])
            wit=read_witness(name,tb,'joined' if name in ('Gray','Foster','Tutte12Cage') else 'witness')
            filtered={}
            for h,(cnt,lower,t) in chain['partial'].items():
                k=int(h);v=chain['by_t'][t];mask=decode(v['mask'])
                assert tb[k][1]==F(t) and v['minimum']==lower and 0<F(lower)<=F(1,4)
                assert max(mask)<3*r and mass(mask)==cnt==v['count']<total
                filtered[k]=(F(lower),mask)
            for k in sorted(phases.keys()|wit.keys()|filtered.keys()):
                if k in ids:continue
                pen,piv=phases.get(k,(None,set()))
                amount,cert,chosen=wit.get(k,(0,None,set()))
                cpen,eligible=filtered.get(k,(None,set()))
                if chosen is None:
                    assert amount==total
                    extra_full.add(k);b[k]=cert;ids.add(k)
                    continue
                if len(chosen|piv|eligible)==r*3:
                    assert mass(chosen|piv|eligible)==total
                    extra_full.add(k);b[k]=min(v for v in (pen,cert,cpen) if v);ids.add(k);combinations+=1
                    continue
                usep=mass(piv-skip);usew=mass(chosen-piv-skip)
                usec=mass(eligible-piv-chosen-skip)
                if usep+usew+usec:partial_points+=1
                for count,method,lower in ((usep,'pivot',pen),(usew,'witness',cert),(usec,'chain',cpen)):
                    if not count:continue
                    assert lower>0
                    points.append(dict(graph=name,gid=k,q=tb[k][0],t=tb[k][1],
                                       method=method+'_partial_excluding_previous',paired=count,proved_lower=lower))
                    partial_cells+=count
                pivot_partial+=usep;witness_partial+=usew;chain_partial+=usec
            del wit
        result.update(pivot_extra_full=len(near_ids),witness_extra_full=len(extra_full),combinations=combinations,
                      partial_cells=partial_cells,partial_points=partial_points,
                      pivot_partial=pivot_partial,witness_partial=witness_partial,chain_partial=chain_partial)
        rc_lo=min(v for k,v in b.items() if tb[k][0])
        assert 0<rc_lo<=rc_hi and all(b[k]>=rc_hi for k in exact if tb[k][0])
        f_lo=min(v for k,v in b.items() if not tb[k][0]);f_hi=F(upper['upper'])
        assert 0<f_lo<=f_hi
        result.update(method='rational bounds and exact extras',tau=c['tree_count'],
             rc_upper_gid=c['upper_at']['gid'],rc_upper_marks=','.join(map(str,c['upper_at']['marks'])),
             tail_count=c['total_points'],min_vertices=c['minimum_vertices_for_negative'],
             low_power=c['low_exact_power'],high_power=c['high_exact_power'],forest_t1e9_lb=c['forest_1e9_lb'],
             extra_count=len(add_ids),direct_count=len(exact))
        rc_lower=b
    for k in sorted(ids):
        q,t=tb[k]
        (rc_ids if q else f_ids).add(k)
        method='polynomial' if n<=36 else ('exact' if k in exact else ('pivot_bound' if k in near_ids else ('continuous_or_cut' if k in band_ids else ('witness_union' if k in extra_full else 'lower_bound'))))
        if n>36 and k in nucleus_ids and k not in exact:method='rank_five_core'
        if n>36 and k in chain_ids and k not in exact:method='chain_filter'
        points.append(dict(graph=name,gid=k,q=q,t=t,method=method,paired=total,proved_lower=rc_lower.get(k,'')))
    result.update(rc_points=len(rc_ids),forest_points=len(f_ids),points=len(ids),cells=len(ids)*total,
        rc_min_lower=rc_lo,rc_min_upper=rc_hi,forest_min_lower=f_lo,forest_min_upper=f_hi,
        rc_min_lower_rounded=sci(rc_lo,14,-1),rc_min_upper_rounded=sci(rc_hi,14,1),
        forest_min_lower_rounded=sci(f_lo,11,-1))
    return result
def run(suffix=''):
    assert len(tb)==781 and len(set(tb))==781 and sum(not x for x,t in tb)==33
    gray=sorted([js(p) for p in R.glob('Gray.g*.json')],key=lambda v:v['index'])
    with (R/f'series{suffix}.tsv').open() as st:
        sy=[{k:(v if k=='graph' else int(v)) for k,v in r.items()} for r in csv.DictReader(st,delimiter='\t')]
    assert len(set(a['graph'] for a in sy))==len(sy)
    if not suffix:
        expected={p.stem for p in D.glob('*.json') if (D/(p.stem+'.reps')).exists()}
        assert len(expected)>=25 and {a['graph'] for a in sy}==expected
        assert len(gray)>=7 and len(set(g['index'] for g in gray))==len(gray)
        assert {p.stem for p in R.glob('Gray.g*.events')}=={p.stem for p in R.glob('Gray.g*.json')}
        for prefix,order in (('cages',[30,32,34,36]),('cages6_',[14,16,18,20,22])):
            for n in order:
                path=R/f'{prefix}{n}.json'
                if not path.exists() and prefix=='cages6_':continue
                v=js(path)
                assert v['exhaustive'] and v['explained']==v['all_labelings']
                assert {j['name'] for j in v['classes']}<=expected
    else:
        for x in sy:x['_allow_incomplete']=True
    extra=[]
    allrows=[summarize(a,gray,extra) for a in sy]
    cov=[r for r in allrows if not r['alias_of']]
    lo=[r for r in cov if r['n']<=36];hi=[r for r in cov if r['n']>36]
    gs=[r for r in sy if r['graph']!='Rand8_30']
    assert len(hi)==4
    tsv(R/f'coverage{suffix}.tsv',allrows)
    tsv(R/f'grid_coverage{suffix}.tsv',extra)
    def sumrows(rs):
        return dict(graphs=len(rs),**{k:sum(v[k] for v in rs) for k in ('paired','double_diam','reps','cells')},
            rc_cells=sum(v['rc_points']*v['paired'] for v in rs),forest_cells=sum(v['forest_points']*v['paired'] for v in rs))
    st={k:sumrows(rs) for k,rs in (('full',lo),('large',hi),('total',cov),('including_alias',allrows))}
    st['full'].update(binary128_complete=sum(r['binary128_complete'] for r in lo),binary128_representative_total=sum(r['binary128_representative_total'] for r in lo))
    st['series']={k:sum(r[k] for r in gs) for k in gs[0] if k.startswith(('L_lt_','L_eq_','L_gt_','geo_','cov_','D_d_','d_below_girth'))}
    st['gray_full_parameter_paired']=1134
    st['gray_full_parameter_extra_cells']=1134*(781-next(r['points'] for r in cov if r['graph']=='Gray'))
    st['pivot_extra_partial_cells']=sum(r['pivot_partial'] for r in hi)
    st['witness_extra_partial_cells']=sum(r['witness_partial'] for r in hi)
    st['chain_extra_partial_cells']=sum(r['chain_partial'] for r in hi)
    st['every_partial']=sum(r['partial_cells'] for r in hi)
    assert st['every_partial']==st['pivot_extra_partial_cells']+st['witness_extra_partial_cells']+st['chain_extra_partial_cells']
    st['all_covered_cells']=st['gray_full_parameter_extra_cells']+st['total']['cells']+st['every_partial']
    assert st['all_covered_cells']==sum(r['paired'] for r in extra if r['graph']!='Rand8_30')+st['gray_full_parameter_extra_cells']
    st['all_whole_laws_paired']=1134+st['full']['paired']
    st['extrema']={}
    for kind,rs in [('whole_rc',lo),('whole_forest',lo),('whole_uf',lo),('all_rc',cov)]:
        tag='forest_min_lower' if kind=='whole_forest' else 'forest_at_one_min' if kind=='whole_uf' else 'rc_min_lower'
        w=min(rs,key=lambda r:F(r[tag]))
        st['extrema'][kind]=dict(name=w['graph'],decimal=sci(w[tag],14))
    (R/f'summary{suffix}.json').write_text(json.dumps(st,sort_keys=True,indent=2)+'\n')
    s=table('图、端点和两端首项', '图 n 围长 直径 四点集代表 配对 双直径 L K',[
        (a['graph'],a['n'],a['girth'],a['diameter'],a['reps'],a['paired'],a['double_diam'],span(a,'L'),span(a,'K')) for a in cov])
    s+=table('完整多项式图的归一化协方差最小值', '图 临时宽度 峰值状态 正q网格 森林网格 等权森林',[
        (a['graph'],a['width'],a['peak'],sci(a['rc_min_lower']),sci(a['forest_min_lower']),sci(a['forest_at_one_min'])) for a in lo])
    s+=table('大图全部端点的已证网格子集', '图 正q点 森林点 正q最小值下界 正q最小值上界 森林最小值下界 森林最小值上界',[
        (a['graph'],a['rc_points'],a['forest_points'],a['rc_min_lower_rounded'],a['rc_min_upper_rounded'],a['forest_min_lower_rounded'],sci(a['forest_min_upper'],11,1)) for a in hi])
    s+=table('低端严格正性（从零右侧至所列上界，含上界）','图 t上界 t=1/10协方差下界 五圈新增整点 路径筛选新增整点 路径筛选新增部分配对项',[
        (a['graph'],a['low_limit'],sci(a['low_tenth'],12,-1),a['nucleus_extra_full'],a['chain_extra_full'],a['chain_partial']) for a in hi])
    if all('near_d0' in a for a in hi):
        s+=table('关键边法的连续范围与补充覆盖', '图 d₁ d₂ d₃ 关键边新增整点 割与交叉新增整点 路径并集再增整点 额外部分配对项',[
            (a['graph'],a['near_d0'],a['near_d1'],a['near_d2'],a['pivot_extra_full'],a['band_extra_full'],a['witness_extra_full'],a['partial_cells']) for a in hi])
    s+=table('连续区间内保证所有配对严格为正的 t 下限', '图 森林 0≤qt≤0.01 1≤qt≤2 全部0≤q≤1 分界qt',[
        (a['graph'],a['forest_T'],a['small_T'],a['critical_T'],a['all_T'],a['split']) for a in hi])
    s+=table('Gray 全端点直接精确求值','q t qt 配对 最小值约 端点',[(a['q'],a['t'],str(F(a['q'])*F(a['t'])),a['count'],a['decimal'],'('+','.join(map(str,a['marks']))+')') for a in gray])
    s+=table('距离和处的归一化 Taylor 系数','图 L<d L=d L>d 有共边测地线 恒负 变号 森林负',[
        (a['graph'],a['L_lt_d'],a['L_eq_d'],a['L_gt_d'],a['geo_shared'],a['cov_d_neg'],a['cov_d_mixed'],a['cov_d_q0_neg']) for a in gs])
    (R/f'coverage{suffix}.md').write_text(s)
    for k in ('full','large','total','extrema'):print(k,st[k])
    print('all covered',st['all_covered_cells'],'all full',st['all_whole_laws_paired'])
if __name__=='__main__':run(*sys.argv[1:])
