"""Verify intervals, quantities and overlap of two families of certified
bounds with full laws / exact point computations. All comparisons exact."""
from fractions import Fraction as F
import sys,json
from pathlib import Path
from readlaw import grid,laws,poly_eval,ratio
from math import comb
if not __debug__:raise RuntimeError('assertions required')
sys.set_int_max_str_digits(100000)
R=Path('results')
def js(x):return json.loads(x.read_text())
def check(name):
    g=js(Path(f'data/{name}.json'))
    n,m=g['n'],g['m'];H=m-n+1;total=g['quads']
    root=R if n>36 else R/'controls';tb=grid()
    p,w=(js(root/f'{name}.{s}.json') for s in ['bands','wbands'])
    assert p['paired']==w['total']==total
    # Check not only endpoints and minima, but the full union of rectangles.
    intervals=[(F(v['a']),F(v['b']),v['T']) for v in p['intervals']+w['layers'] if v['T']]
    tail=[(F(v['b']),v['high_T']) for v in p['intervals'] if 'high_T' in v]
    def covers(a,b,T):
        v=a
        for l,r,t in sorted(intervals+[(a0,max(F(60),b),t) for a0,t in tail]):
            if t<=T and l<=v:v=max(v,r)
        assert v>=b,(name,a,b,T,v)
    for v in w['combined']:covers(F(v['a']),F(v['b']),v['T'])
    covers(F(0),F(1,100),p['small_T'])
    covers(F(1),F(2),w['critical_T'])
    for j in [w,p]:
        covers(F(0),F(j['split']),j['all_T'])
        assert any(k==F(j['split']) and v<=j['all_T'] for k,v in tail)
    a=F(p['sqrt_max_q']);assert a>0 and a*p['small_T']**2<=F(16,25) and a*F(25,16)<=F(1,10000)
    assert F(w['critical_max_q'])*w['critical_T']==1
    amount=0;controls={}
    if n<=36:
        for i,z,rows in laws(f'laws/{name}.bin'):
            for j,u in enumerate(rows):controls[i,j]=u
    elif name=='Gray':
        from gray_boundary import read
        controls=read()[0]
    sets={}
    for d in [p,w]:
        for k,b in d['bounds'].items():
            k=int(k);b=F(b);assert 0<b<=F(1,4)
            sets[k]=max(sets.get(k,0),b)
    for k,lb in sets.items():
        q,t=tb[k]
        A,B=q.as_integer_ratio();C,D=t.as_integer_ratio()
        if controls:
            W={(b,e):A**e*B**(H-e)*C**b*D**(m-b) for b in range(m+1) for e in range(H+1)}
            for (i,j),c in controls.items():
                x,y,z,v=(sum(W[s]*f for s,f in P.items()) for P in c)
                assert (x*v-y*z)*lb.denominator>=(x+y+z+v)**2*lb.numerator,(name,k,i,j)
                amount+=1
        if name=='Gray' and (R/f'Gray.g{k}.events').exists():
            for s in list(open(R/f'Gray.g{k}.events'))[1:]:
                assert ratio(list(map(int,s.split()[3:])))>=lb;amount+=1
    print('BANDS_AUDIT',name,'closed_intervals',len(intervals),'combined',len(w['combined']),'all_T',w['all_T'],
          'critical_T',w['critical_T'],'points',len(sets),'marked_tests',amount,flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:check(x)
