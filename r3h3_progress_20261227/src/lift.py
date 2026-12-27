"""Sharpness of the *multivariate* high-defect coefficient window.
This is deliberately a coefficient test, never a covariance counterexample."""
from pathlib import Path
from collections import deque,Counter
import itertools,json,hashlib,sys

def components(n,E):
    p=list(range(n))
    def f(x):
        while x!=p[x]:
            p[x]=p[p[x]];x=p[x]
        return x
    k=n
    for x,y in E:
        a,b=f(x),f(y)
        if a!=b:p[b]=a;k-=1
    return k,[f(i) for i in range(n)]

def check_graph(n,E):
    assert n!=12 and len(E)==n*3//2 and len({tuple(sorted(e)) for e in E})==len(E)
    adj=[set() for _ in range(n)]
    for a,b in E:
        assert 0<=a<n and 0<=b<n and a!=b
        adj[a].add(b);adj[b].add(a)
    assert {len(x) for x in adj}=={3}
    g=n+1
    for a in range(n):
        d=[-1]*n;d[a]=0;q=[a];pred=[-1]*n
        for i in q:
            for j in adj[i]:
                if d[j]<0:d[j]=d[i]+1;q.append(j);pred[j]=i
                elif pred[j]!=i and pred[i]!=j:g=min(g,d[i]+d[j]+1)
                assert d[i]%2!=d[j]%2
        assert min(d)>=0
    return g,[r%2 for r in d]

def build(name):
    base=json.loads(Path('data/'+name+'.json').read_text());n=base['n'];E=base['edges']
    g,color=check_graph(n,E)
    e=E[0];f=next(s for s in E if set(s).isdisjoint(e))
    core=[]
    for j in range(3):
        a=2*j;b=a+2
        core.extend([(a,b),(b,a+1),(a+1,b+1),(b+1,a)])
    left=[[] for j in range(8)];right=[[] for j in range(8)]
    inn=[];out=[]
    for j in range(8):
        removed=[e] if j in (0,1,6,7) else [e,f]
        for a,b in removed:
            if color[a]:a,b=b,a
            assert (color[a],color[b])==(0,1)
            left[j].append(j*n+a);right[j].append(j*n+b)
        edges=[s for s in E if s not in removed]
        # Each module remains connected after deletion of any further edge.
        for i in range(len(edges)):assert components(n,edges[:i]+edges[i+1:])[0]==1
        inn.extend((j*n+a,j*n+b) for a,b in edges)
    for x,y in core:out.append((left[x].pop(),right[y].pop()))
    assert all(not L for L in left+right)
    E2=inn+out;gg,_=check_graph(8*n,E2);assert gg>=g
    num,cc=components(8*n,inn);assert num==8
    assert len({cc[j*n] for j in range(8)})==8
    marks=[i*n for i in (0,1,6,7)]
    # Every intact layer must show both colours in a connected split.
    # Exhaust all local colourings of the four K2,2 cross edges in one
    # interface. Each split module has two cut edges internally or more.
    for vals in itertools.product(range(2),repeat=8):
        s=sum(vals[k]!=vals[k+1] for k in range(0,8,2))
        if any(len(set(vals[i:i+4]))<2 for i in (0,4)):continue
        cuts=sum(vals[2*i+j]!=vals[4+2*j+i] for i,j in itertools.product(range(2),repeat=2))
        assert cuts>=2-s
    cnt=Counter()
    for S in range(256):
        if not(S&1) or S&2 or ((S>>6)^(S>>7))&1==0:continue
        cross=[(u,v) for u,v in core if ((S>>u)^(S>>v))&1]
        if components(8,[uv for uv in core if uv not in cross])[0]==2:cnt[len(cross)]+=1
    assert min(cnt)==6
    c=Counter()
    for mask in range(1<<len(core)):
        r=[uv for i,uv in enumerate(core) if mask>>i&1]
        b=[uv for i,uv in enumerate(core) if not (mask>>i&1)]
        kr,R=components(8,r);kb,B=components(8,b)
        c[kr+kb-2]+=(R[0]==R[1])*((R[6]==R[7])-(B[6]==B[7]))
    c={k:v for k,v in sorted(c.items()) if v}
    assert c=={2:16,3:-20,4:22,5:31,6:10,7:1}
    sample=dict(name='Lift_'+name,n=8*n,m=len(E2),girth=gg,marks=marks,
            edges=E2,external_edges=out,quotient=core,K=6,coefficient_by_q=c,
            meaning='Coefficient of the product of external missing-edge variables only. No negative covariance.')
    data=json.dumps(sample,sort_keys=True,indent=1)+'\n'
    Path('results/lift_'+name+'.json').write_text(data)
    print(name,8*n,gg,'common quotient bonds',sorted(cnt.items()),'defect coefficient',c,'sha256',hashlib.sha256(data.encode()).hexdigest())

if __name__=='__main__':
    for name in ['Heawood','TutteCoxeter']:build(name)
