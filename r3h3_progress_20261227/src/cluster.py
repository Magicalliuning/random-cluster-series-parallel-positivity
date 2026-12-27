"""Endpoint bounds using the size of a cyclic block. Integer combinatorial
tables are formed once. No floating comparison enters the certificates."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from collections import Counter
import json,sys
from pathlib import Path
from readlaw import grid
from sharpen import contraction_floor

def tree_number(j):
    return 3*comb(2*j+3,j)//(2*j+3)

def rank_gap(g):
    return (g-2)//3

def code_len(g,j):
    return sum(1+((g-1)>>i) for i in range(j))

def tau_table(n,g,proper):
    # Griesmer length of cycle code, plus 3-edge connectivity in parent.
    a=[1];support=0
    for j in range(1,n//2+2):
        support+=1+((g-1)>>(j-1))
        lower=max(3*j if proper else 3*(j-1),support)
        a.append((a[-1]*lower+j-1)//j)
    return a

def root_cube(x):
    assert x>=0
    v=1<<((x.bit_length()+2)//3)
    while True:
        z=(2*v+x//(v*v))//3
        if z>=v:break
        v=z
    assert v**3<=x<(v+1)**3
    return v

def ncuth(n,m,e):
    # Unordered cuts of size e. Use (1+y^3)^(n-1)/y^(2e)
    # at y^3=min(1,a/b), a=2e, b=3(n-1)-a.
    a=2*e;b=3*(n-1)-a
    entropy=(1<<(n-1)) if a>=b else root_cube((a+b)**(a+b)//(a**a*b**b))
    return min(comb(m,e-1)//e,entropy)

def budgets(n,D,b):
    # For each s and cap n-s, min sum of boundary lower bounds
    # over >= b nonempty pieces of total size s and part size <= cap.
    out=[None]*n
    inf=10*n
    for s in range(b,n):
        cap=min(s,n-s)
        cost=[0]+[inf]*s
        # 'many' allows any number of parts.
        for j in range(1,s+1):
            cost[j]=min(cost[j-i]+D[i] for i in range(1,min(j,cap)+1))
        # Prepend b more, disallowing an empty piece.
        for r in range(1,b+1):
            cost=[inf]*r+[min(cost[j-i]+D[i] for i in range(1,min(j-r+1,cap)+1)) for j in range(r,s+1)]
        assert 3*b<=cost[s]<=3*s
        out[s]=cost[s]
    return out

def polyval(c,x):
    # Values have a common denominator. Horner in integers.
    a,b=x.as_integer_ratio();z=0;d=1
    for u in reversed(c):z=z*a+d*u;d*=b
    return F(z,d//b)

def coefficient_list(c):
    assert c and min(c)>=0
    return [c.get(j,0) for j in range(max(c)+1)]

class Cluster:
    def __init__(self,n,g,bd,v0):
        self.n=n;self.g=g;self.D=bd
        self.v0=v0;self.m=m=n*3//2
        b=v0-1
        assert len(bd)==n and min(bd[1:])>=3
        W=tau_table(n,g,True);self.W=W
        self.count5=[0]*(n+1)
        for s in range(1,n+1):
            slots=(s+2-(bd[s] if s<n else 0))//2
            if slots>=5:
                ways=W[5] if s<n else tau_table(n,g,False)[5]
                self.count5[s]=tree_number(s-1)*comb(slots,5)//ways
        # Ordered shores with both induced subgraphs connected.
        dp=budgets(n,bd,b);self.budget=dp
        mass=Counter();detail=[];unord={e:ncuth(n,m,e) for e in range(3,n+1)}
        for s in range(b,n):
            u=n-s
            h=max(b,(s+u-1)//u)
            if h>s:continue
            top=min(s+2,u+2)
            for e in range(bd[s],top+1,2):
                assert e%2==s%2
                ms=(3*s-e)//2
                # A connecting tree on s vertices loses at least h-1 edges.
                # All internal edges lose at least j edges by boundary count.
                j=max(h-1,(dp[s]-e+1)//2)
                if j>ms:continue
                # Every such set of failures contains a j-subset including
                # at least h-1 failures of the fixed spanning tree on S.
                ways=sum(comb(s-1,v)*comb(ms-s+1,j-v) for v in range(h-1,min(j,s-1)+1))
                ns=min(comb(n,s),unord[e]*(2 if s==u else 1),
                       2*tree_number(s-1)//W[(s+2-e)//2],
                       (n*tree_number(u-1))//(u*W[(u+2-e)//2]))
                assert ns>0 and ways>0
                mass[e+j]+=ways*ns
                detail.append((s,e,dp[s],h,ms,j,ns,ways))
        self.mass=coefficient_list(mass);self.detail=detail
        self.first_mass=min(mass)
    @lru_cache(None)
    def low_parts(self,L,T,g_floor,t):
        r=1-1/(1+t)**2
        if 2*r>=1:return 0,1
        first=max(L+1+rank_gap(self.g),g_floor-4)
        H=[0]*(self.n+5)
        for s in range(first,self.n+1):H[s+4]=self.count5[s]
        err=polyval(H,r)
        # Path avoidance. Integer exponent rounded up.
        k=F(L+3,2)/(1-2*r)
        a=(k.numerator+k.denominator-1)//k.denominator
        return T*(t/(1+t)**2)**L*(1-r)**a,err/2

    def low(self,L,T,g_floor,t,q=F(0)):
        main,err=self.low_parts(L,T,g_floor,t)
        if not main:return -1
        scale=min(F(1),q**(-2*(self.m-self.n+1))-1) if q else F(1)
        return main-scale*err

    @lru_cache(None)
    def backups(self,i):
        # In G-C remove k chosen edges of a fixed spanning forest.
        # Keep only choices for which both shores remain connected.
        r=self.m-self.n+2-i
        assert r>=0
        ways=[1]
        for j in range(r):
            u=r-j
            b=max(code_len(self.g,u),3*u)-r
            if b<=0:break
            ways.append((ways[-1]*b+j)//(j+1))
            assert ways[-1]<=comb(self.n-2,j+1)
        return tuple(ways)

    @lru_cache(None)
    def reliable(self,i,rho):
        val=(1-rho)**(self.n-2)*polyval(self.backups(i),rho)
        assert 0<=val<=1
        return val

    @lru_cache(None)
    def penalty(self,x):
        r=1/(1+x);rho=2*r-r*r
        return min(F(1),polyval(self.mass,rho))/2
    def high(self,ranges,q,t,reliability=None):
        x=q*t
        if not q or x<1:return None
        r=1/(1+x);rho=2*r-r*r;u=1/x;m=self.m
        rel=(1+m*u+comb(m,2)*u*u)/(1+u)**m
        penalty=min(1,(q/rel)**2*(1-q**(2*self.n-4)))*self.penalty(x)
        good=(1-rho)**(self.n-2)
        best=F(1)
        for k,intervals in ranges.items():
            v=F(0)
            for i,(lo,hi) in enumerate(intervals,k):
                if not lo:continue
                p=1/(1+t*((1+x)**i-1)/x)
                chance=self.reliable(i,rho) if reliability is None else max(good,reliability(i,rho))
                v+=lo*p*(1-p)*chance
            if v<=penalty:return None
            best=min(v,best)
        return best-penalty
    def info(self):
        return dict(min_vertices=self.v0,lower_rank_gap=rank_gap(self.g),
                    negative_high_mass=self.mass,negative_low_mass_at_rank5=self.count5,
                    minimum_total_boundaries=self.budget,proper_tau=self.W)
    def write(self,path):
        with open(path,'w') as f:
            print('s','boundary','parts_cost','parts_min','internal_m','internal_missing','shores','choices',sep='\t',file=f)
            for a in self.detail:print(*a,sep='\t',file=f)

def test(name,v0):
    r=json.loads(Path('results/'+name+'.tail.json').read_text())
    n=r['n'];g=r['girth'];m=r['m'];_,bd=contraction_floor(g,n,F(r['flow_check']['flow']),v0)
    B=Cluster(n,g,bd,v0)
    low={};high={}
    for row in open('results/'+name+'.low'):
        L,T=map(int,row.split()[6:8])
        low[L]=min(T,low.get(L,T))
    for row in open('results/'+name+'.high2'):
        k,*v=map(int,row.split()[5:])
        if k not in high:high[k]=[(i,i) for i in v[:3]]
        else:high[k]=[(min(i,x),max(j,x)) for x,(i,j) in zip(v,high[k])]
    near=[]
    for t in (F(1,1000),F(1,100),F(1,50),F(1,30),F(1,20),F(1,10)):
        if min(B.low(L,T,r['low_nonnegative_below'],t) for L,T in low.items())>0:near.append(str(t))
    index=[];xb=[]
    for j,(q,t) in enumerate(grid()):
        if q*t<2:continue
        v=B.high(high,q,t)
        if v:index.append(j);xb.append(q*t)
    print(name,v0,'low',near,'floor',next(i for i,v in enumerate(B.mass) if v),
          'points',len(index),'min_x',min(xb),'added',len(set(index)-set(r['bond_indices'])-set(r['high_indices'])),
          'min_x(q=1/2)',next(x for x in range(3,2001) if B.high(high,F(1,2),F(2*x))),flush=True)
if __name__=='__main__':
    for name in sys.argv[2:]:test(name,int(sys.argv[1]))
