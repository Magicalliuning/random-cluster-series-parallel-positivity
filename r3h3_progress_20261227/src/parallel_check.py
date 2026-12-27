"""Tiny exact check for PARALLEL_LINKS.md. 9 vertices, 15 edges, no search."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import prod
if not __debug__:raise RuntimeError("assertions required")
q=F(2,5);B=10**5
# The four internal pairs (0,1),...,(6,7) have weight B.
# A four-port star at vertex 8 and two single links run between regions 0 and 1.
star=[(0,8,1),(1,8,2),(2,8,3),(3,8,4)]
direct=[(0,2,1),(1,3,2),(2,4,3),(3,5,2),(4,6,5),(6,0,2),(0,4,3)]
links=[star]+[[e] for e in direct]
edges=[(2*i,2*i+1,B) for i in range(4)]+star+direct
assert len(edges)==15 and max(y for x,y,z in edges)==8
left=(1+1)*(1+2)-1;right=(1+3)*(1+4)-1
classes=[(2+5*(left+right),5*left*right)]+[(1,z) for x,y,z in direct]
ends=[(0,1)]+[(x//2,y//2) for x,y,z in direct]
ports=[{0,1,2,3}]+[{x,y} for x,y,z in direct]
extmask=[15<<4]+[1<<(i+8) for i in range(7)]
def merge(u,a,b):
    a=u[a];b=u[b]
    if a!=b:
        lo,hi=sorted((a,b))
        for j in range(len(u)):
            if u[j]==hi:u[j]=lo
def pieces(u):
    w={}
    return tuple(w.setdefault(x,len(w)) for x in u)
def ev(p):return 2*int(p[0]==p[2])+int(p[1]==p[3])
def part(mask):
    u=list(range(9));v=1
    while mask:
        j=mask&-mask;mask-=j
        a,b,z=edges[j.bit_length()-1];v*=z;merge(u,a,b)
    c=len(set(u))
    return pieces(u[:8:2]),pieces(u[1:8:2]),v*(2**c)*(5**(9-c))
def success(mask):
    return (mask>>8)<<1|int(bool(mask&48) and bool(mask&192))
def joined(pi,s):
    u=list(pi)
    for i,(x,y) in enumerate(ends):
        if s>>i&1:merge(u,x,y)
    return pieces(u)
def submasks(x):
    a=x
    while True:
        yield a
        if not a:break
        a=(a-1)&x
@lru_cache(None)
def reference(allow,pi):
    law={};states={}
    for s in submasks(allow):
        r=joined(pi,s);k=len(set(r))
        z=prod(wx[(s>>i)&1] for i,wx in enumerate(classes) if allow>>i&1)
        law[s]=2**k*5**(4-k)*z;states[s]=r
    return law,states
def tv(A,B):
    a=sum(A.values());b=sum(B.values())
    return F(sum(abs(A[h]*b-B[h]*a) for h in set(A)|set(B)),2*a*b)
def covariance(A):
    return F(A[0]*A[3]-A[1]*A[2],sum(A.values())**2)
free=tuple(range(4));full=(1<<len(links))-1
J,partJ=reference(full,free);jlaw=Counter()
for s,y in J.items():jlaw[ev(partJ[s])]+=y
observed=[Counter(),Counter()];tested=0;strict=0;goodcases=0
for I in range(16):
    bad=sum(1<<i for i,p in enumerate(ports) if any(x%2 and not (I>>(x//2))&1 for x in p))
    gap=sum(v for i,v in enumerate(extmask) if bad>>i&1)
    good=full^bad
    grouped=defaultdict(Counter)
    for ext in range(1<<11):
        m=I|(ext<<4);pi,off,w=part(m);s=success(m)&good
        observed[0][ev(pi)]+=w;observed[1][ev(off)]+=w
        grouped[m&gap][s,pi]+=w
    for fix,items in grouped.items():
        pi=part(I|fix)[0];S=success(fix)
        larger=joined(free,S)
        assert all(pi[i]!=pi[j] or larger[i]==larger[j] for i in free for j in free)
        strict+=pi!=larger
        ref,proj=reference(good,pi)
        assert len(items)==len(ref)
        c=sum(items.values());d=sum(ref.values())
        assert all(items[s,proj[s]]*d==c*w for s,w in ref.items())
        bare,pp=reference(good,free)
        for s in ref:
            if joined(pp[s],S)==pp[s]:
                assert proj[s]==pp[s] and ref[s]==bare[s];goodcases+=1
        tested+=1
b=2;P=len(set(tuple(sorted(e)) for e in ends))
epsilon=(4+4*b*q**(1-2*b)*P)/(1+B)
assert epsilon<1 and strict>0 and goodcases>0
print('CONDITIONAL_OK vertices',9,'configurations',1<<15,'groups',tested,'strict_refinements',strict,'agreements',goodcases)
for label,A in zip(('anchor','non_anchor'),observed):
    v=tv(A,jlaw);diff=abs(covariance(A)-covariance(jlaw))
    assert 0<diff<=v<=epsilon
    print('TV_OK',label,'covariance_difference',diff,'tv',v,'bound',epsilon)
