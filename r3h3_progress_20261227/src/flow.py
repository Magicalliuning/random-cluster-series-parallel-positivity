"""Exact cut-size certificate using fractional unit geodesic flow and a Moore bound."""
if not __debug__:
    raise RuntimeError('assertions required')
import math,json,sys
def _no_dup_pairs(pairs):
    obj={}
    for k,v in pairs:
        if k in obj:raise ValueError(f'duplicate JSON key: {k!r}')
        obj[k]=v
    return obj
def _no_float(tok):raise ValueError(f'float forbidden in exact JSON: {tok!r}')
def _no_const(tok):raise ValueError(f'non-finite JSON constant forbidden: {tok!r}')
def _no_bool(x):
    if isinstance(x,bool):raise ValueError('bool forbidden in exact JSON')
    if isinstance(x,dict):
        for v in x.values():_no_bool(v)
    elif isinstance(x,list):
        for v in x:_no_bool(v)
    return x
def _load_strict_json(text):
    return _no_bool(json.loads(text,object_pairs_hook=_no_dup_pairs,parse_float=_no_float,parse_constant=_no_const))
from fractions import Fraction as F
from pathlib import Path
from collections import deque

def bound(name,b):
    g=_load_strict_json(Path("data/"+name+".json").read_text());n=g['n'];E=g['edges']
    assert type(n) is int and type(g['girth']) is int
    adj=[[] for i in range(n)]
    for i,j in E:adj[i].append(j);adj[j].append(i)
    load={tuple(e):F(0) for e in E}
    for k in range(n):
        d=[-1]*n;ways=[0]*n;d[k]=0;ways[k]=1;q=[k]
        for x in q:
            for y in adj[x]:
                if d[y]<0:d[y]=d[x]+1;q.append(y)
                if d[y]==d[x]+1:ways[y]+=ways[x]
        flow=[F(1,2)]*n
        for x in q[::-1]:
            for y in adj[x]:
                if d[y]==d[x]-1:
                    a=flow[x]*ways[y]/ways[x]
                    load[min(x,y),max(x,y)]+=a
                    flow[y]+=a
        assert flow[k]==F(n,2)
    C=max(load.values());u=max(s for s in range(n//2+1) if s*(n-s)<=b*C)
    # If the connected small shore has a cycle, repeatedly remove leaves.
    # The resulting core has size j, degrees 2,3 and at most b degree-2 vertices.
    # The average-degree even-girth Moore bound is exact rational here.
    g0=g['girth'];feasible=[]
    for j in range(g0,u+1):
        h=F(2*j-min(b,j),j)
        if j>=2*sum(h**i for i in range(g0//2)):
            feasible.append(j)

    # A safe upper bound when j is feasible uses the smallest boundary
    # of a core satisfying the Moore test, before restoring leaves.
    v=b-2
    for j in feasible:
        for c in range(j%2,min(j,b)+1,2):
            h=F(2*j-c,j)
            if j>=2*sum(h**i for i in range(g0//2)):
                v=max(v,j+b-c)
    v=min(u,v)
    return dict(name=name,n=n,g=g0,b=b,flow=str(C),upper=u,feasible=feasible,limit=v)

if __name__=='__main__':
    for name in sys.argv[1:]:
        b= {'Foster':10,'Gray':9,'Harries':9,'Tutte12Cage':9}.get(name,8)
        r=bound(name,b)
        Path('data/'+name+'.flow').write_text(json.dumps(r,sort_keys=True)+'\n')
        print(r,flush=True)
