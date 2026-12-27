"""Summarise signed Taylor and cut coefficients, retaining orbit weights.
Only exact polynomial signs enter the tables. For q in (0,1) use the
substitution q=x/(1+x); store actual crossing roots separately."""
from math import comb
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from readlaw import grid
import json,sys
R=Path('results'); D=Path('data')
def polynomial(s):
    return tuple(map(int,s.split(',')))
def clean(P):
    i=len(P)
    while i>1 and not P[i-1]:i-=1
    return tuple(P[:i])
def num(P,q):
    a,b=q.as_integer_ratio()
    y=0;t=1
    for z in P[::-1]:
        y=y*a+t*z;t*=b
    return y
def sg(x):
    return 'neg' if x<0 else 'pos' if x>0 else 'zero'
@lru_cache(None)
def analyse(P):
    d=len(P)-1
    h=[sum(P[j]*comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
    if min(h)>=0:return ('pos' if max(h) else 'zero'),'-'
    if max(h)<=0:return 'neg','-'
    if d==1:
        root=F(-P[0],P[1]);assert 0<root<1
        return 'mixed',str(root)
    # Quadratic Bernstein might include a spurious negative middle.
    if d==2:
        candidates={F(0),F(1)}
        x=F(-P[1],2*P[2])
        if 0<x<1:candidates.add(x)
        signs=[num(P,r) for r in candidates]
        if min(signs)<0<max(signs):return 'mixed','quadratic'
        if not 0<x<1 or num(P,x)!=0:return ('pos' if max(signs)>0 else 'neg'),'-'
        return 'touch',str(x)
    raise AssertionError(('need extra sign test',P))
def table(path):
    return [tuple(map(int,s.split())) for s in open(path)]
def analyse_graph(name,roots,byq):
    g=json.loads((D/f'{name}.json').read_text())
    n=g['n'];m=g['m'];h=g['girth'];count=g['quads']
    reps=table(D/f'{name}.reps')
    lows=table(R/f'{name}.low');highs=table(R/f'{name}.high2');l2=table(R/f'{name}.low2')
    assert len(lows)==len(highs)==len(l2)==3*len(reps)
    path=R/f'{name}.distance' if n<=36 else R/f'{name}.ears'
    C=Counter();seen=set();polys={k:Counter() for k in ('cov_d','cov_L1','cov_high1','D_d')}
    ends=defaultdict(set)
    short=table(R/f'{name}.short')
    for row in list(open(path))[1:]:
        v=row.split();i,p,mu,d,L,share=map(int,v[:6]);assert (i,p) not in seen;seen.add((i,p))
        key=i*3+p;lo,hi,lo2=lows[key],highs[key],l2[key]
        assert lo[:5]==hi[:5]==lo2[:5] and lo[4:7]==(mu,d,L) and lo[8]==share
        a,b,c,e=lo[:4];T=lo[7];assert lo2[5:7]==(L,T)
        K,B,N1,N2,beta=hi[5:]
        one,more,UC,constant,E=lo2[7:]
        assert (constant,E)==(more-L*T-one-3*UC,more+(2*m-L)*T-one-3*UC)
        assert E>=0 and (2*m-K)*B+N1-beta>0
        low2=clean((constant,UC));high2=clean((N1-K*B-beta,beta))
        C['paired']+=mu
        for tag,z in (('L',L),('T',T),('K',K),('B',B),('d',d)):
            ends[tag].add(z)
        C['double_diam']+=mu*(d==2*g['diameter'])
        C[['L_gt_d','L_eq_d','L_lt_d'][(L<=d)+(L<d)]]+=mu
        C['geo_shared']+=mu*bool(share)
        C['L_lt_d_without_geo']+=mu*(not share and L<d)
        C['no_geo_leader']+=mu*(not lo[10])
        C['unicyclic']+=mu*(UC>0)
        assert not share or L<d
        det=polynomial(v[6]);cov=polynomial(v[7])
        assert min(det)>=0
        assert L!=d or det==cov==(T,)
        assert L<=d or (det==cov==(0,))
        assert L>=d or det[0]>0
        if d<h:
            w=short[key];assert w[:8]==lo[:7]+(h,)
            assert cov==(w[8+h-1+d-1],) and det==(w[8+2*(h-1)+d-1],)
            C['d_below_girth']+=mu
            C['cov_d_below_girth_neg']+=mu*(cov[0]<0)
        if n<=36:assert polynomial(v[8])==low2
        else:
            cj=[(0,)]+[polynomial(u) for u in v[12:]]
            assert len(cj)==d+1
            for j in range(1,min(d+1,h)):
                assert cj[j]==(short[key][7+j],)
            if L+1<=d:
                z=tuple(sum((-1)**(L+1-i)*comb(L,i-1)*(cj[i][k] if k<len(cj[i]) else 0) for i in range(1,L+2)) for k in range(3))
                assert clean(z)==low2
        for tag,P in [('cov_d',cov),('D_d',det),('cov_L1',low2),('cov_high1',high2)]:
            pol=clean(P);polys[tag][pol]+=mu
            sign,root=analyse(pol)
            C[tag+'_'+sign]+=mu
            C[tag+'_depends_q']+=mu*(len(pol)>1)
            C[tag+'_q0_'+sg(pol[0])]+=mu
            if sign in ('mixed','touch'):
                roots.append((name,i,p,mu,a,b,c,e,L,d,K,tag,','.join(map(str,pol)),root))
            if tag=='cov_d' and sign in ('neg','mixed','touch'):
                assert L<d
                if not share:C['cov_d_'+sign+'_without_geo']+=mu
        assert analyse(det)[0] in ('pos','zero')
    assert len(seen)==len(lows) and C['paired']==count and g['double_diam']==C['double_diam']
    for tag,rows in polys.items():
        for q in sorted(set(q for q,t in grid())):
            if not q and tag=='cov_high1':continue
            sums=Counter()
            for pol,qty in rows.items():sums[sg(num(pol,q))]+=qty
            assert sum(sums.values())==count
            byq.append((name,tag,str(q),sums['neg'],sums['zero'],sums['pos']))
        for s in ('neg','zero','pos','mixed','touch','depends_q','q0_neg','q0_zero','q0_pos'):
            C[tag+'_'+s]+=0
    for k in ('L_gt_d','L_eq_d','L_lt_d','cov_d_neg_without_geo','cov_d_mixed_without_geo'):C[k]+=0
    assert C['L_lt_d']==C['L_lt_d_without_geo']+C['geo_shared']
    info=dict(graph=name,n=n,girth=h,diameter=g['diameter'],reps=len(reps),**C)
    for k,z in ends.items():info[k+'_min']=min(z);info[k+'_max']=max(z)
    print('SERIES',name,'paired',C['paired'],'d (-,0,+,mixed)',*[C['cov_d_'+k] for k in ['neg','zero','pos','mixed']],
          'forest_neg',C['cov_d_q0_neg'],'L+1 (-)',C['cov_L1_neg'],'high1 (-,mix)',C['cov_high1_neg'],C['cov_high1_mixed'],flush=True)
    return info
def write(path,keys,rows):
    with (R/path).open('w') as f:
        print(*keys,sep='\t',file=f)
        for r in rows:print(*r,sep='\t',file=f)
def run(names,suffix=''):
    roots=[];byq=[];res=[]
    for a in names:res.append(analyse_graph(a,roots,byq))
    keys=list(dict.fromkeys(k for r in res for k in r))
    write('series'+suffix+'.tsv',keys,([r.get(k,0) for k in keys] for r in res))
    write('series_roots'+suffix+'.tsv','graph id pairing mult a b c d L distance_sum K series coeffs root'.split(),roots)
    write('series_by_q'+suffix+'.tsv','graph series q negative zero positive'.split(),byq)
if __name__=='__main__':
    names=sys.argv[1:];s=''
    if names[0].startswith('--suffix='):s=names.pop(0).split('=')[1]
    run(names,s)
