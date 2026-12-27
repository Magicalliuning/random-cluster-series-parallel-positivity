"""Integer regression for the two contraction rounds. Test small multigraphs
only as controls of the local hypothesis A, not as instances of the girth theorem."""
from math import comb
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
if not __debug__:raise RuntimeError("enable assertions")
def constants():
    assert Q(1,4)+Q(3,4)<=1 and 2*3**2>4**2
    assert 8*3**2>8**2
    assert Q(1,32)*Q(31,32)**8*Q(5,8)**2>=Q(1,128)
    assert Q(15,16)+Q(4,5)**8/4<1 and Q(4,5)**16< Q(1,16)
    assert 4*7**24<8**24
    assert Q(3,4)*Q(7,8)*Q(15,16)**2>Q(1,2)
    count=0
    for g in range(64,4098,2):
        r=1<<(g//4);s=3<<(g//2-3);R=g//2-1
        assert r<s and 2*((1<<(g//2))-1)>=2*s and r>=64*g
        assert 3**R>=r*2**R and 2*g*g<=r and 3*s+1<=1<<g
        assert r<=1<<(g//2)
        for lam in (2,3,5,32,100):
            for z in (1,2,16,1024):
                p=4 if lam==2 else 6
                eps=Q(1,z**p);w=Q(1,4*z)
                assert (4*w**3/(1-w)+w**lam/(1-w))**2<=eps
                count+=1
    print('SCALES_ARITHMETIC',count,flush=True)
def test(name,n,edges,stages):
    assert 2<=n<=10
    allv=(1<<n)-1
    def parent(p,u):return next(v for v in p if v&u)
    def graph(p):
        T=Counter()
        for a,b,m in edges:
            u=parent(p,1<<a);v=parent(p,1<<b)
            if u!=v:T[min(u,v),max(u,v)]+=m
        return T
    def cross(t,a,b):return bool(t&a)!=bool(t&b)
    def conn(t,p,E):
        u=parent(p,t&-t)
        while True:
            z=u
            for a,b in E:
                if a&t and b&t and (a|b)&z:z|=a|b
            if z==u:return z==t
            u=z
    def merge(z,a,b):
        u=parent(z,a);v=parent(z,b)
        if u==v:return z
        return tuple(sorted([w for w in z if w!=u and w!=v]+[u|v]))
    def retained(z,t):return all(x&t in (0,x) for x in z)
    def finish(z,E,L):
        while True:
            v=next((x for x in z if x.bit_count()<L),0)
            if v==0:return z
            a,b=next((a,b) for a,b in E if cross(v,a,b))
            z=merge(z,a,b)
    def phase(p,L,A,d,denom):
        E=graph(p)
        C={}
        for j in range(1,len(p)):
            for blocks in combinations(p,j):
                t=sum(blocks)
                if not conn(t,p,E):continue
                k=sum(m for (a,b),m in E.items() if cross(t,a,b))
                if t.bit_count()<L:assert k>=j*A,(name,p,t,k,A,j)
                elif (allv^t).bit_count()>=L and t&1 and conn(allv^t,p,E):C[t]=k
        unit=d.denominator**sum(E.values())
        # Exact product law. An entire bundle of multiplicity m is closed
        # with probability d**m, otherwise its endpoints are merged.
        mass=Counter({p:1})
        for (a,b),m in E.items():
            q=d.numerator**m;tot=d.denominator**m
            Z=Counter()
            for z,w in mass.items():
                Z[z]+=q*w;Z[merge(z,a,b)]+=(tot-q)*w
            mass=Z
        assert sum(mass.values())==unit
        out=Counter()
        cert=Counter()
        ends={t:{u for a,b in E if cross(t,a,b) for u in (a,b)} for t in C}
        for z,w in mass.items():
            x=finish(z,E,L);out[x]+=w
            for t,k in C.items():
                if not retained(z,t):continue
                if all(parent(z,u).bit_count()>=L for u in ends[t]):
                    assert retained(x,t)
                    cert[t]+=w
        assert sum(out.values())==unit and all(min(x.bit_count() for x in z)>=L for z in out)
        for t,k in C.items():
            assert cert[t]*denom**k>=unit,(name,t,k,L)
        return Counter({z:Q(w,unit) for z,w in out.items()}),len(mass),len(C)
    start=tuple(1<<i for i in range(n));forest=Counter({start:Q(1)})
    P=1
    for L,A,d,denom in stages:
        P*=denom
        nxt=Counter();count=cases=0
        for z,w in forest.items():
            T,m,c=phase(z,L,A,d,denom)
            count+=m;cases+=c
            for v,b in T.items():nxt[v]+=w*b
        assert sum(nxt.values())==1
        forest=nxt
        E=graph(start)
        cuts=0
        for t in range(1,allv,2):
            if min(t.bit_count(),(allv^t).bit_count())<L:continue
            if not (conn(t,start,E) and conn(allv^t,start,E)):continue
            prob=sum(w for z,w in forest.items() if retained(z,t))
            k=sum(m for (a,b),m in E.items() if cross(t,a,b))
            assert prob*P**k>=1
            cuts+=1
        assert cuts and cases
        print('SCALES_CONTRACTION',name,'L',L,'local_bonds',cases,'temporary_partitions',count,
              'outputs',len(nxt),'full_bonds',cuts,flush=True)
constants()
p1=(2,Q(1,2),Q(1,32),128)
p2=(4,64,Q(3,4),2)
for name,n,E in [('cube',8,[(u,u^i) for u in range(8) for i in [1,2,4] if u<u^i]),
                 ('cycle',8,[(v,(v+1)%8) for v in range(8)]),
                 ('ladder',8,[(v,v+4) for v in range(4)]+[(v,v+1) for v in range(8) if v%4!=3])]:
    test(name,n,[(a,b,1) for a,b in E],[(4,Q(1,2),Q(1,32),128)])
    test(name+'*64',n,[(a,b,64) for a,b in E],[p1,p2])
