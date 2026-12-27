"""Independent exact regressions for the marked-subgraph decomposition.
Set contraction, path union, simultaneous internal connection and a raw
double sum are implemented separately. Pure integer and Fraction arithmetic."""
if not __debug__:
    raise RuntimeError('assertions required')
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
def sub(m):
    s=m
    while True:
        yield s
        if not s:break
        s=(s-1)&m
def regression(tag,n,edges,marks,q,x):
    m=len(edges);allm=2**m-1;assert len(set(marks))==4
    def connected(z):
        p=list(range(n))
        for j,(a,b) in enumerate(edges):
            if not z>>j&1:
                u,v=p[a],p[b]
                p=[u if s==v else s for s in p]
        return p
    P=[connected(z) for z in range(2**m)]
    k=[len(set(i)) for i in P]
    def core(z):
        cells=P[z];M=set(cells[a] for a in marks)
        adj=[[] for _ in range(n)]
        for i,(a,b) in enumerate(edges):
            c,d=cells[a],cells[b]
            if c==d:continue
            adj[c].append((d,1<<i));adj[d].append((c,1<<i))
        keep=0
        def visit(a,s,t):
            nonlocal keep
            if a in M:keep|=t
            for v,b in adj[a]:
                if not (1<<v)&s:visit(v,s|1<<v,t|b)
        for a in M:visit(a,1<<a,0)
        return keep
    cores=list(map(core,range(allm+1)))
    valid={S for S in range(allm+1) if S==cores[S]}
    assert set(cores)==valid
    def interface(S):
        T=set(marks)
        for j,e in enumerate(edges):
            if S>>j&1:T.update(e)
        return [(a,b) for a,b in combinations(sorted(T),2) if P[S][a]==P[S][b]]
    def success(z,eq):return all(P[z][a]==P[z][b] for a,b in eq)
    lists={S:interface(S) for S in valid}
    for Z,s in enumerate(cores):
        assert [i for i in sub(Z) if i in valid and success(Z,lists[i])]==[s]
    a,b,c,d=marks;hit=[(z[a]==z[b])+2*(z[c]==z[d]) for z in P]
    r,j=q.as_integer_ratio();u,v=x.as_integer_ratio()
    def weight(z,N,M):
        assert k[z]>=N and z.bit_count()<=M
        return r**(k[z]-N)*j**(n-k[z])*u**z.bit_count()*(v-u)**(M-z.bit_count())
    base=[weight(z,1,m) for z in range(allm+1)]
    Z=sum(base);direct=Counter()
    for i,w in enumerate(base):
        if not hit[i]&1:continue
        for z,c1 in enumerate(base):
            if (hit[i]^hit[z])&2:
                direct[cores[i|z]]+=(w*c1 if hit[i]&2 else -w*c1)
    det=sum(direct.values());out=[sum(w for h,w in zip(hit,base) if h==i) for i in range(4)]
    assert det==out[0]*out[3]-out[1]*out[2]
    assert det>0
    pairs=0;reduced=False;used=0;nonedge=0
    for S in valid:
        h=k[S];l=S.bit_count()
        assert all(P[S][a]!=P[S][b] for i,(a,b) in enumerate(edges) if S>>i&1)
        # Inside: no crossings allowed, free disconnected interior.
        left={}
        for z in sub(allm^S):
            count=k[S|z]-h
            left[z]=r**count*j**(n-h-count)*u**z.bit_count()*(v-u)**(m-l-z.bit_count())
        inside=0
        eq=lists[S]
        for a0,wa in left.items():
            if not success(S|a0,eq):continue
            for b0,wb in left.items():
                t=S|a0|b0
                if success(t,eq):
                    inside+=wa*wb
                    if k[t]>h:reduced=True
        # Outside: each crossing missing at least once. Q powers cleared
        # independently of inside; no reference to the raw array 'direct'.
        right={z:r**(k[z]-1)*j**(h-k[z])*u**z.bit_count()*(v-u)**(l-z.bit_count()) for z in sub(S)}
        outer=0
        for A in sub(S):
            for red in sub(S^A):
                q1=S^red;q2=red|A
                if hit[q1]&1 and (hit[q1]^hit[q2])&2:
                    outer+=right[q1]*right[q2]*(1 if hit[q1]&2 else -1)
                pairs+=1
        assert inside*outer==direct[S],(S,inside,outer,direct[S])
        if outer:used+=1
        Zh=sum(left.values())
        assert Zh*j**(h-1)*(v-u)**l<=Z and Zh*v**l>0
        ratio=F(Zh*j**(h-1)*(v-u)**l,Z)
        # A spanning forest independently bounds d_S by n-h.
        assert (1-x)**(l+n-h)<=ratio<=1
        assert (1-x)**(2*(n-h))<=F(inside,Zh*Zh)<=1
        if h==2 and hit[S]==0:
            assert outer==j**(2*(h-1))*(u*v)**l*q*(1-x**l)
        if h>=2 and any(k[Z0]>h for Z0 in sub(allm) if cores[Z0]==S):nonedge+=1
    assert reduced and used>0
    print('CORE',tag,'q',q,'x',x,'marks',marks,'partitions',len(valid),'nonzero',used,
          'nontrivial_periphery',nonedge,'cross_sequences',pairs,'double_subsets',(allm+1)**2,
          'cov',F(det,Z*Z),'all_groups_equal=1',flush=True)
if __name__=='__main__':
    assert F(15,16)*(F(15,16)**2-F(1,15))-F(1,8)>F(1,2)
    assert F(384,8192)<F(1,16)
    assert 8192*(66+10*64**2)<=2**17*64**2
    assert F(54,1)*(F(16,15)**2)<64
    k33=[(i,j) for i in range(3) for j in range(3,6)]
    regression('K33',6,k33,(0,1,3,4),F(1,2),F(2,5))
    regression('K33',6,k33,(0,3,1,4),F(2,7),F(1,101))
    # K4 and a triangle with a single common vertex. Explicitly creates
    # peripheral blocks even when all components are singletons.
    extra=list(combinations(range(4),2))+[(0,4),(4,5),(5,0)]
    regression('K4_triangle',6,extra,(0,1,2,3),F(1,9),F(9,10))
    regression('K4_triangle',6,extra,(5,2,1,3),F(3,4),F(1,11))
