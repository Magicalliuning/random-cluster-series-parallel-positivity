"""Deterministic constructions and seeded samples. All graph checks use the generated edge lists."""
import random, itertools, json, sys
from pathlib import Path
from math import comb
from collections import deque

def add(name,n,E,g,kind="named",seed=None):
    E=sorted({tuple(sorted(e)) for e in E})
    assert n!=12 and len(E)*2==3*n
    adj=[set() for _ in range(n)]
    for i,j in E:
        assert 0<=i<j<n
        adj[i].add(j);adj[j].add(i)
    assert set(map(len,adj))=={3}
    girth=n+1;D=[]
    for a in range(n):
        ds=[-1]*n;ds[a]=0;qu=deque([a]);par=[-1]*n
        while qu:
            i=qu.popleft()
            for j in adj[i]:
                if ds[j]<0:ds[j]=ds[i]+1;par[j]=i;qu.append(j)
                else:
                    assert ds[i]%2!=ds[j]%2
                    if par[i]!=j and par[j]!=i:girth=min(girth,ds[i]+ds[j]+1)
        assert min(ds)>=0
        D.append(ds)
    assert girth==g,(name,girth)
    diam=max(map(max,D))
    pairs=[(i,j) for i,j in itertools.combinations(range(n),2) if D[i][j]==diam]
    anti=sum(len(set(x+y))==4 for x,y in itertools.combinations(pairs,2))
    # Check deletion of each single vertex, hence biconnectivity.
    for skip in range(n):
        seen={int(skip==0)};st=list(seen)
        while st:
            for j in adj[st.pop()]:
                if j!=skip and j not in seen:st.append(j);seen.add(j)
        assert len(seen)==n-1
    meta=dict(name=name,n=n,m=len(E),girth=girth,diameter=diam,diam_pairs=len(pairs),
              double_diam=anti,quads=3*comb(n,4),source=kind,seed=seed)
    print(meta,flush=True)
    Path('data/'+name+'.json').write_text(json.dumps(dict(**meta,edges=E),sort_keys=True)+'\n')
    Path('data/'+name+'.in').write_text(f'{n} {len(E)}\n'+''.join(f'{i} {j}\n' for i,j in E))
    return meta

def gp(n,k):
    return [(i,(i+1)%n) for i in range(n)]+[(n+i,n+(i+k)%n) for i in range(n)]+[(i,i+n) for i in range(n)]

def lcf(n,L):
    assert n%len(L)==0
    return [(i,(i+1)%n) for i in range(n)]+[(i,(i+L[i%len(L)])%n) for i in range(n)]

def tc():
    points=list(itertools.combinations(range(6),2))
    cols=[s for s in itertools.combinations(range(15),3) if len(set().union(*(points[i] for i in s)))==6]
    return [(i,15+j) for j,s in enumerate(cols) for i in s]

def dyck():
    return [(x,y) for i in range(8) for x,y in (
        (i,(i+1)%8),(i,8+i),(8+i,16+(i+1)%8),(8+i,16+(i-1)%8),
        (16+i,24+i),(24+i,24+(i+3)%8))]

def gray():
    points=list(itertools.product(range(3),repeat=3))
    return [(i,27+9*d+3*p[(d+1)%3]+p[(d+2)%3]) for i,p in enumerate(points) for d in range(3)]

def random6(n,seed):
    """Three random perfect matchings, conditioned on simplicity, no squares and connectedness."""
    r=random.Random(seed);h=n//2
    a=list(range(h));b=a[:];c=a[:]
    for it in range(200000):
        r.shuffle(b);r.shuffle(c)
        if any(i==j or i==k or j==k for i,j,k in zip(a,b,c)):continue
        nbr=[(1<<i)|(1<<j)|(1<<k) for i,j,k in zip(a,b,c)]
        if any((x&y).bit_count()>1 for x,y in itertools.combinations(nbr,2)):continue
        s=1
        for _ in range(h):
            for x in nbr:
                if x&s:s|=x
        if s.bit_count()!=h:continue
        return [(i,j+h) for M in (a,b,c) for i,j in enumerate(M)]
    raise ValueError(n)

if __name__=='__main__':
    add('Heawood',14,lcf(14,[5,-5]),6)
    add('MobiusKantor',16,gp(8,3),6)
    add('Pappus',18,lcf(18,[5,7,-7,7,-7,-5]),6)
    add('Desargues',20,gp(10,3),6)
    add('Nauru',24,gp(12,5),6)
    add('TutteCoxeter',30,tc(),8)
    add('Dyck',32,dyck(),6)
    add('Gray',54,gray(),8)
    add('Harries',70,lcf(70,[-29,-19,-13,13,21,-27,27,33,-13,13,19,-21,-33,29]),10)
    add('Foster',90,lcf(90,[17,-9,37,-37,9,-17]),10)
    add('Tutte12Cage',126,lcf(126,[17,27,-13,-59,-35,35,-11,13,-53,53,-27,21,57,11,-21,-57,59,-17]),12)
    for n in range(20,37,2):
        seed=20261227000+n
        add(f'Rand6_{n}',n,random6(n,seed),6,'conditioned_matchings',seed)
