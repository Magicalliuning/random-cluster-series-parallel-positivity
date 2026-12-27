"""Independent finite checks of the partition regrouping, derivative, and
constants in HIGH_GIRTH and RELIABILITY. These are regression tests, not
formal proofs of the universal inequalities. No frontier code is used."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import json

def submasks(s):
    i=s
    while True:
        yield i
        if i==0:return
        i=(i-1)&s
def constant_checks():
    assert F(54*48*27**48,32**48)<1
    assert 54*4*54**4<256**4
    assert 6*2*54**2<256**2
    assert F(16,15)*F(54,2048)*(3+F(6,64)+F(1,64))<F(1,8)
    assert F(15,16)*F(7,8)-F(1,7)-F(1,8)>F(1,2)
    assert F(16,15)*F(54,2**18)*(360+F(258,64**2)+1944*F(54,2**18)**2)<F(1,8)
    assert (F(11,4))**5<16**2
    assert F(9,4)/(1-F(9,128))<F(5,2)
    for g in range(64,4097,2):
        r0=g//4-2;r1=(g-1).bit_length()
        assert 4*r0+4<g and 4*(g+1)<=2**(r0-1)
        assert 2*r1<g-1 and 2*(1+3*(2**(2*r1)-1))*3<=72*g*g
        assert 20*g*g*2<=3*2**(g//2)
        assert 16*(g+1)/(1-F(2,g-2))+3<=20*g
        assert 4/(1-F(2,g-2))<=5
        assert 2*9**2<g*g
        if g>=128:
            j=g//32
            assert (j*54**(j+1))**4<=2**g
        if g>=1152:
            j=g//24
            assert (j*54**(j+1))**4<=2**g
    print('CONSTANTS even_g=64..4096 boundary_and_rounding_ok=1',flush=True)

def check():
    # K3,3 is 3-edge-connected, has treewidth 3 and is small enough for a
    # simultaneous labelled check of all 45 pairings and all cuts.
    n=6
    edges=[(i,j) for i in range(3) for j in range(3,6)]
    m=len(edges);M=2**m;mask=M-1
    labs=[]
    for i,j,k,l in combinations(range(n),4):
        labs.extend([(i,j,k,l),(i,k,j,l),(i,l,j,k)])
    assert len(labs)==45
    def counted(z):
        c=[{i} for i in range(n)]
        for h,(i,j) in enumerate(edges):
            if (z>>h)&1:continue
            v=c[i]|c[j]
            for r in v:c[r]=v
        S=sum(1<<h for h,(i,j) in enumerate(edges) if j not in c[i])
        xy=tuple((j in c[i])+2*(l in c[k]) for i,j,k,l in labs)
        return len({min(s) for s in c}),S,xy
    H=[counted(z) for z in range(M)]
    pieces=defaultdict(Counter);b=[]
    for z,(h,S,xy) in enumerate(H):
        assert z&S==S
        pieces[S][(S^z).bit_count()]+=1
        b.append(sum(H[z|(1<<i)][0]-h for i in range(m) if not (z>>i)&1))
    assert all(H[S][1]==S for S in pieces)
    derivative_checks=0;pair_checks=0
    for num,den in [(1,5),(3,20),(1,1000)]:
        for base in range(M):
            e=m-base.bit_count();succ=0;der=0;expected=0
            nums=Counter()
            for u in submasks(mask^base):
                y=base|u
                if H[y][0]!=H[base][0]:continue
                h=u.bit_count();a=num**h*(den-num)**(e-h)
                succ+=a;expected+=a*b[y]
                der+=a*(num*e-den*h)
                for i,j in combinations([i for i in range(m) if (u>>i)&1],2):nums[i,j]+=a
            assert succ>0 and der==num*expected
            assert max(nums.values(),default=0)*den**2<=num*num*succ
            derivative_checks+=1;pair_checks+=comb(e,2)
    print('RELIABILITY connected_partitions',len(pieces),'derivatives',derivative_checks,'conditional_two_edge',pair_checks,flush=True)
    cuts=[[C for C in pieces if H[C][0]==2 and not H[C][2][i]] for i in range(len(labs))]
    # A multivariate coefficient, with no averaging over the choice of
    # double-closed edges. alpha has positive support exactly on the cuts S.
    D=defaultdict(Counter);groups=0;nonzero=0;checked=0
    for S in pieces:
        k=[min((C.bit_count() for C in cc if C&S==C),default=99) for cc in cuts]
        size=S.bit_count()
        for A in submasks(S):
            T=S^A;w=A.bit_count()
            buckets=defaultdict(Counter)
            for red in submasks(T):
                ka,sa,xa=H[S^red]
                kb,sb,xb=H[A|red]
                checked+=1
                for i,(p,r) in enumerate(zip(xa,xb)):
                    if p&1 and (p^r)&2:
                        buckets[i][ka+kb-2]+=1 if p&2 else -1
            for i,u in buckets.items():
                norm=sum(map(abs,u.values()))
                if not norm:continue
                nonzero+=1
                e=size-k[i]
                assert e>=0 and H[S][0]<=e+2
                if not e:assert norm==1 and u[1]==1
                else:assert norm<=54**e
                for h,c in u.items():
                    if c<0:assert h>=2
                    if c:D[S,w,h][i]+=c
            groups+=1
    total_checked=0;tail_checked=0
    for a,d,xn,xd in [(1,2,1,10000),(1,5,3,7),(7,8,2,9),(1,3,1,2),(1,1,1,4)]:
        dist=[[0]*4 for i in labs]
        for s,(h,S,xy) in enumerate(H):
            k=s.bit_count()
            value=a**(h-1)*d**(n-h)*xn**k*(xd-xn)**(m-k)
            for i,j in enumerate(xy):dist[i][j]+=value
        target=[p*r-z*y for p,z,y,r in dist]
        P=xn*(2*xd-xn);Q=(xd-xn)**2
        def rel(S,p,q):
            return sum(c*p**i*q**(m-S.bit_count()-i) for i,c in pieces[S].items())
        reliab={S:rel(S,P,Q) for S in pieces}
        truth=[0]*len(labs)
        for (S,w,h),co in D.items():
            e=S.bit_count()
            s=reliab[S]*xn**(e+w)*(xd-xn)**(e-w)*a**h*d**(2*n-2-h)
            for i,c in co.items():truth[i]+=c*s
        assert truth==target and min(target)>0
        total_checked+=len(labs)
        if 54*xn<xd:
            v=F(54*xn,xd);rho=F(P,xd*xd);x=F(xn,xd);q=F(a,d)
            for limit in range(3,m+1):
                failure=F(0)
                for B in range(M):
                    if B.bit_count()>limit:continue
                    T=mask^B
                    R=sum(v**s.bit_count()*(1-v)**(T.bit_count()-s.bit_count())
                          for s in submasks(T) if H[B|s][0]==H[B][0])
                    failure=max(failure,1-R)
                residual=sum(comb(m,l)*rho**l for l in range(limit+1,m+1))
                for i in range(len(labs)):
                    main=sum(x**C.bit_count() for C in cuts[i] if C.bit_count()<=limit)
                    if not main:continue
                    val=F(truth[i],d**(2*n-2)*xd**(2*m))
                    assert val>=q*(1-x)*(1-failure)*main-q*q*(failure/(1-failure)*main+residual)
                    tail_checked+=1
    print('GROUP_CHECK K33 assignments',checked,'groups',groups,'nonzero_multi',nonzero,
          'partition_vs_direct',total_checked,'tail_bounds',tail_checked,'all_pass=1',flush=True)
if __name__=='__main__':
    constant_checks();check()
