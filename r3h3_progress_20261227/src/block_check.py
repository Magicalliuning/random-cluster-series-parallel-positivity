"""Finite structural checks for BLOCK_TREES.md. Not probabilistic evidence."""
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from collections import deque
from math import comb
import json
def graph(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        assert a!=b and b not in adj[a]
        adj[a].add(b);adj[b].add(a)
    return adj
def bfs(adj,a):
    d={a:0};q=[a]
    for u in q:
        for v in adj[u]:
            if v not in d:d[v]=d[u]+1;q.append(v)
    return d
def example(name):
    return json.loads(Path('data/'+name+'.json').read_text())
def ports(name):
    g=example(name);n=g['n'];E=g['edges'];ad=graph(n,E);d=bfs(ad,0)
    c={i:d[i]%2 for i in d}
    edge=next((a,b) for a,b in E if min(d[a],d[b])>=3)
    units={}
    for p in (2,3,5):
        left=[a for a in range(n) if a or p==2];f={a:i for i,a in enumerate(left)}
        es=[(f[a],f[b]) for a,b in E if a in f and b in f and (p==3 or (a,b)!=edge)]
        P=([f[a] for a in sorted(ad[0])] if p!=2 else [])+([f[a] for a in edge] if p!=3 else [])
        L=graph(len(left),es);assert len(set(P))==p and len(bfs(L,0))==len(L)
        assert all(len(s)==3-(v in P) for v,s in enumerate(L))
        assert all(v not in L[u] for u,v in combinations(P,2))
        # Test all connected induced sets of size below girth.
        sets={frozenset((v,)) for v in range(len(left))};seen=0
        for s in range(1,g['girth']):
            more=set()
            for U in sets:
                assert len(U)==s
                exits=[v for u in U for v in L[u] if v not in U]
                assert len(exits)==s+2-len(set(P)&U)
                assert 2*len(exits)>=s and 6*(len(exits)-2)>=s-1
                seen+=1
                if s+1<g['girth']:more.update(U|{v} for v in exits)
            sets=more
        color=[c[i] for i in left]
        if p>=3:assert len({color[j] for j in P[:3]})==1
        if p!=3:assert color[P[-2]]!=color[P[-1]]
        print('PORTS',name,p,'deleted',edge if p!=3 else None,'connected_sets',seen,flush=True)
        units[p]=(es,P,color)
    return units
def prune(T):
    count=best=0
    for marks in combinations_with_replacement(range(len(T)),4):
        live=set(range(len(T)));chosen=set(marks)
        while True:
            gone={u for u in live-chosen if len(T[u]&live)<2}
            if not gone:break
            live-=gone
        chosen|={u for u in live if len(T[u]&live)>=3}
        assert 1<=len(chosen)<=6
        unseen=set(range(len(T)))-chosen
        while unseen:
            q=[unseen.pop()];nb=set()
            for u in q:
                for v in T[u]:
                    if v in unseen:unseen.remove(v);q.append(v)
                    elif v in chosen:nb.add(v)
            assert 1<=len(nb)<=2
        count+=1;best=max(best,len(chosen))
    assert count==comb(len(T)+3,4)
    return count,best
def build(tag,family,tree,copies):
    T=graph(len(tree)+1,tree)
    total,peak=prune(T)
    U=ports(family);H=example('Heawood')
    h=graph(14,H['edges']);c=bfs(h,0)
    edges=[];colors=[];cross={}
    def add(k,color):
        E,P,C=U[k];n=len(colors);flip=color^C[P[0]]
        colors.extend(v^flip for v in C);edges.extend((u+n,v+n) for u,v in E)
        return [v+n for v in P]
    for i,nei in enumerate(T):
        st=sorted(nei);assert len(st)<=14
        main=[]
        for v in range(14):
            a=add(5 if v<len(st) else 3,c[v]%2)
            main.append(a[:3])
            if len(a)==5:cross[i,st[v]]=a[3:]
        for a,b in H['edges']:
            u=main[a].pop()
            for j in range(copies[i]):
                x,y=add(2,1-colors[u]);edges.append((u,x));u=y
            edges.append((u,main[b].pop()))
        assert all(not t for t in main)
    for i,j in tree:
        a,b=cross[i,j];s,t=cross[j,i]
        if colors[a]==colors[s]:s,t=t,s
        edges.extend([(a,s),(b,t)])
    N=len(colors);A=graph(N,edges)
    assert len(bfs(A,0))==N and all(len(row)==3 for row in A)
    assert all(colors[u]!=colors[v] for u,v in edges)
    g=example(family)['girth'];short=False
    for v in range(N):
        par={v:-1};d={v:0};q=[v]
        for i in q:
            if d[i]>=g//2:continue
            for j in A[i]:
                if j not in d:par[j]=i;d[j]=d[i]+1;q.append(j)
                elif par[i]!=j and par[j]!=i:
                    z=d[i]+d[j]+1;assert z>=g;short|=z==g
    assert short
    ans=dict(name=tag,template=family,tree=tree,copies=copies,n=N,m=len(edges),girth=g,
            four_block_placements=total,maximum_retained=peak,edges=sorted(sorted(e) for e in edges))
    Path(f'results/block_{tag}.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print('BLOCK_GRAPH',tag,'n',N,'m',len(edges),'girth',g,'placements',total,'max_kept',peak,flush=True)
def check_ineligible():
    # The diameter-three skeleton itself admits no isolated spare edge.
    h=example('Heawood');A=graph(h['n'],h['edges'])
    for v in A:
        assert len(v)==3
    for x in range(h['n']):
        d=bfs(A,x)
        assert max(d.values())==3 and all(min(d[u],d[v])<3 for u,v in h['edges'])
    print('CORRECTLY_EXCLUDED Heawood five-port choice',flush=True)
check_ineligible()
build('star','MobiusKantor',[(0,i) for i in range(1,15)],[0]+[i%3 for i in range(14)])
build('fork','TutteCoxeter',[(0,1),(1,2),(2,3),(3,4),(2,5),(5,6),(6,7),(6,8),(8,9)],[i%3 for i in range(10)])
