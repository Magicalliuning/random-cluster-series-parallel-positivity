"""Rooted connected-set bounds and a fractional spanning tree cut bound.
Exact arithmetic throughout. Only the cut-entropy term uses a tunable r0;
any valid choice gives an upper bound, no optimization oracle is needed."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

def low_margin(L,T,g_floor,t,rank_gap=0):
    j=max(L+5+rank_gap,g_floor)
    # [z^j] A^3 = 3/(2j+3) binom(2j+3,j), A=1+z*A^2.
    count=3*comb(2*j+3,j)//(2*j+3)
    rho=1-1/(1+t)**2
    return T*t**L/(1+t)**(4*L+6)-count*rho**j/2

def contraction_floor(g,n,load,minimum_vertices=9):
    # Boundary degree of a component of (V,common open edges). It is a cut
    # of G. Both sides obey the average-degree Moore inequality when b<=s.
    def possible(s,b):
        if b>s:return True
        return s>=2*sum((2-F(b,s))**i for i in range(g//2))
    D=[0]
    for s in range(1,n):
        v=next(b for b in range(3,n*3//2+1)
               if b%2==s%2 and s*(n-s)<=b*load and possible(s,b) and possible(n-s,b))
        D.append(v)
    # At least minimum_vertices components. Merging any two parts in this
    # relaxed size bound is not assumed safe, so allow all counts explicitly.
    inf=10*n;v=[0]+[inf]*n;best=inf
    for cnt in range(1,n+1):
        v=[inf]*cnt+[min(v[s-k]+D[k] for k in range(1,min(n-1,s-cnt+1)+1)) for s in range(cnt,n+1)]
        if cnt>=minimum_vertices:best=min(best,v[n])
    return (best+1)//2,D

@lru_cache(None)
def bond_weight_tail(n,m,j,rho):
    # Bound all sizes at least j.  With y^2>=rho, a cut C satisfies
    # rho^|C| <= (rho/y^2)^j E[(y^3)^|C intersect T|].
    # Kruskal + separation supplies a distribution with marginals <= 2/3.
    if j>m:return F(0)
    assert 0<rho<1
    # Pick the two nearest permilles to the stationary point of
    # (1+y^3)^(n-1) / y^(2j), plus a safe endpoint; only valid y are used.
    a,b=1,1000
    while a<b:
        h=(a+b)//2
        if h**3*(3*(n-1)-2*j)>=2*j*10**9:a,b=a,h
        else:a=h+1
    ans=F(2**(n-1))*rho**j
    for i in (a-1,a):
        y=F(i,1000)
        if y*y<rho:continue
        val=(rho/(y*y))**j*(1+y**3)**(n-1)
        ans=min(ans,val)
    # Distinct same-size cuts differ on at least 4 edges, by 3-edge
    # connectivity and parity. Use the resulting binomial packing tail.
    x=rho*F(m-j+1,j+1)
    if x<1:
        a=comb(m,j-1)//j
        # Bound the whole series before rounding. Using the floor in
        # the leading binomial instead would not bound all later terms.
        ans=min(ans,F(comb(m,j-1),j)*rho**j/(1-x))
    return ans

def high_margin(hi,m,n,q,t,min_vertices=9,reliable=None):
    x=q*t
    if not q or x<1:return None
    u=1/x;r=1/(1+x);rho=2*r-r*r
    # The case q=1 is a valid estimate as well. For a negative product of
    # event differences each copy is disconnected, hence a factor q^2.
    rel=(1+m*u+comb(m,2)*u*u)/(1+u)**m
    b=min_vertices-2
    tail=min(F(1),comb(n-2,b)*rho**b)
    penalty=min(F(1),q*q*(1-q**(2*n-4))/(rel*rel))*tail/2
    connected=(1-rho)**(n-2)
    def positive(i):
        p=1/(1+t*((1+x)**i-1)/x)
        return p*(1-p)*(connected if reliable is None else reliable(i,rho))
    least=F(1)
    for k,ranges in hi.items():
        a=sum((lo if v>=0 else up)*v for i,(lo,up) in enumerate(ranges,k)
              for v in [positive(i)-penalty*rho**i])
        if a<=0:return None
        z=a-penalty*bond_weight_tail(n,m,k+3,rho)
        if z<=0:return None
        least=min(least,z)
    return least
