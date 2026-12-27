"""Regression of BLOCK_CUT.md. Check every set of projected marks in four block trees."""
from collections import defaultdict, Counter, deque
from itertools import combinations,product
from math import comb
if not __debug__:raise RuntimeError("assertions required")

def edge(u,v):
    assert u!=v
    return (min(u,v),max(u,v))
def adj(E):
    a=defaultdict(set)
    for u,v in E:a[u].add(v);a[v].add(u)
    return dict(a)
def component(A,w,allowed):
    q=[w];S=set(q)
    for u in q:
        for v in A[u]&allowed-S:
            S.add(v);q.append(v)
    return S
def simple_block(kind):
    # Codes: K4, K5, K33, wheel with a five-edge rim, bridge,
    # and block subdivisions. All examples include a nonplanar or K4 block.
    raw=kind.rstrip('*')
    if raw=='B':E={(0,1)}
    elif raw=='K33':E=set(product(range(3),range(3,6)))
    elif raw=='W5':E={(0,u) for u in range(1,6)}|{edge(u,u%5+1) for u in range(1,6)}
    else:
        assert raw in ('K4','K5')
        E=set(combinations(range(int(raw[1])),2))
    for i in range(len(kind)-len(raw)):
        u,v=sorted(E)[i%len(E)];E.remove((u,v))
        w=max(max(z) for z in E)+1
        E|={edge(u,w),edge(v,w)}
    return E
def make(spec):
    blocks=[];n=1;maps=[]
    for k,parent,at in spec:
        attach=0 if parent is None else maps[parent][at]
        E=simple_block(k);m=len(adj(E));M=[attach,*range(n,n+m-1)];n+=m-1
        maps.append(M)
        blocks.append({edge(M[u],M[v]) for u,v in E})
    return n,blocks

def check(spec,label):
    n,F=make(spec)
    assert n!=12
    E=set().union(*F);A=adj(E);I=range(n)
    assert len(A)==n and sum(map(len,F))==len(E) and len(component(A,0,set(I)))==n
    # Independent incidence, articulation, and local rank checks.
    B=[adj(J) for J in F];D=max(len(row) for H in B for row in H.values())
    T=adj({(u,n+i) for i,H in enumerate(B) for u in H})
    assert len(T)==n+len(F) and sum(map(len,T.values()))==2*(len(T)-1)
    assert len(component(T,0,set(T)))==len(T)
    rank4=True
    for H,J in zip(B,F):
        for v in H:
            left=set(H)-{v}
            assert component(H,min(left),left)==left
        r=len(J)-len(H)+1
        rank4 &= r<=4
        assert r<=4 or sum(len(x)>=3 for x in H.values())<=5
    who={e:i for i,f in enumerate(F) for e in f}
    count=0;mult=0;best=[0]*5
    for z in range(1,5):
      for P in combinations(I,z):
        count+=1;mult+=comb(3,z-1)
        # Prune every unmarked leaf, retaining block and point nodes.
        V=set(T);d={v:len(x) for v,x in T.items()}
        leaves=[v for v in T if d[v]<=1 and v not in P]
        for v in leaves:
            V.remove(v)
            for u in T[v]&V:
                d[u]-=1
                if d[u]==1 and u not in P:leaves.append(u)
        assert all(v in V for v in P)
        S={u for u in V if u>=n and d[u]>=3}
        W0=set(P)|{u for u in V if u<n and d[u]>=3}
        for u in S:W0.update(T[u]&V)
        W=set(W0)
        for a in S:W.update(v for v,h in B[a-n].items() if len(h)>=3)
        assert len(S)<=2 and W&V==W0 and len(W)<=22
        assert all(d[u]>=2 for u in V if u>=n)
        # Explicitly trace corridors instead of using the closed count.
        corridors=set();owner={}
        for u in W0:
            for v in T[u]&V-S:
                x,y=u,v;used=[]
                while y not in W0:
                    if y>=n:used.append(y-n)
                    assert y not in S
                    h,=(T[y]&V)-{x};x,y=y,h
                key=edge(u,y);corridors.add(key)
                for h in used:
                    if h in owner:assert owner[h]==key
                    owner[h]=key
        for a in S:owner[a-n]=a
        assert {i+n for i in owner}=={u for u in V if u>=n}
        assert len(corridors)==len(W0)+len(S)-1-sum(d[u] for u in S)<=5
        # Remove W in the full H, including all inactive branches.
        # Components touching one retained point can be absorbed.
        left=set(I)-W;reduced=defaultdict(list);needed=0
        while left:
            C=component(A,next(iter(left)),left);left-=C
            contacts=[(v,who[edge(u,v)]) for u in C for v in A[u]&W]
            ends={v for v,i in contacts}
            assert 1<=len(ends)<=2
            if len(ends)==1:continue
            o,={owner[i] for v,i in contacts}
            reduced[o].append(tuple(sorted(ends)));needed+=len(contacts)
        for u,v in E:
            if u in W and v in W:
                reduced[owner[who[u,v]]].append((u,v));needed+=2
        faces=sum((u in W)+(v in W) for i in owner for u,v in F[i])
        assert needed<=faces<=28*D
        if rank4:assert faces<=98
        assert set(reduced)==S|corridors
        for c in corridors:assert set(reduced[c])=={c}
        for a in S:
            R=reduced[a];i=a-n
            assert set(adj(R))==W&set(B[i])
            assert len(R)-len(adj(R))==len(F[i])-len(B[i])
            assert len(adj(R))<=9 or len(R)-len(adj(R))+1<=4
        best=list(map(max,best,(len(S),len(corridors),len(W),faces,needed)))
    assert mult==comb(n+3,4)
    print('BLOCK_CUT',label,'vertices',n,'edges',len(E),'blocks',len(F),'rank4',rank4,
          'sets',count,'multisets',mult,'maxima_S_c_W_faces_needed',*best,flush=True)
    return best

def direct():
    # q=2/5, z_e=(e+2)/7. All quantities have a common integer denominator.
    n,F=make([('K4',None,0),('K4',0,3),('K4',1,3)])
    J=[e for f in F for e in sorted(f)]
    assert n==10 and len(J)==18
    def laws(lo,hi,vertices,links):
        z=Counter()
        for m in range(1<<(hi-lo)):
            p=list(range(n));k=vertices;v=1
            def root(u):
                while u!=p[u]:u=p[u]
                return u
            for i in range(lo,hi):
                if not (m>>(i-lo))&1:v*=7;continue
                v*=i+2;a,b=map(root,J[i])
                if a!=b:k-=1;p[a]=b
            key=tuple(int(root(a)==root(b)) for a,b in links)
            z[key]+=v*2**k*5**(vertices-k)
        return z
    L=laws(0,6,4,[(0,1),(0,3),(1,3)])
    M=laws(6,12,4,[(3,6)])
    R=laws(12,18,4,[(8,9),(6,8),(6,9)])
    U=laws(0,18,10,[(0,1),(8,9),(0,8),(1,9),(0,9),(1,8)])
    lifted=Counter()
    for (a,b,c),(d,),(e,f,g) in product(L,M,R):
        lifted[a,e,b*d*f,c*d*g,b*d*g,c*d*f]+=L[a,b,c]*M[d,]*R[e,f,g]
    assert lifted=={k:4*v for k,v in U.items()}
    for i in (0,2,4):
        w=Counter()
        for h,v in U.items():w[h[i],h[i+1]]+=v
        assert w[0,0]*w[1,1]>=w[0,1]*w[1,0]
    print('BLOCK_CUT_WEIGHTS 3 K4, 262144 configurations, all six events jointly matched, patterns',len(U),flush=True)

if __name__=='__main__':
    runs=[]
    runs.append(check([('K33**',None,0),('K4*',0,6),('K4',0,3),('B',0,5),('K4',3,1)],'two_levels'))
    runs.append(check([('K5**',None,0),('K5*',0,6),('K5',1,5),('B',1,3)],'subdivided_cliques'))
    runs.append(check([('K4',None,0)]+[('K4',0,0)]*5,'fan'))
    runs.append(check([('K33',None,0),('K33*',0,2),('B',1,5),('K33',2,1)],'two_centers'))
    assert max(a[0] for a in runs)==2
    direct()
