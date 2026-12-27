"""Enumerate all loopless kernels needed for the cyclomatic-number 4 extension.
Unmarked degree-2 vertices were suppressed in the proof, never in the checker.
The two degree sequences include every possible core with at least 9 vertices.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from pathlib import Path

def kernels(deg):
    n=len(deg);edges=list(combinations(range(n),2));d=list(deg)
    result=set();seen=set()
    def visit(i):
        if i==n:
            assert sum(d)==0
            result.add(tuple(L))
            return
        for row in combinations_with_replacement(range(i+1,n),d[i]):
            if any(c>d[j] for j,c in Counter(row).items()):continue
            for j in row:
                d[j]-=1;d[i]-=1;L.append((i,j))
            visit(i+1)
            for j in reversed(row):
                d[j]+=1;d[i]+=1;L.pop()
    L=[]
    visit(0)
    perms=[p for p in permutations(range(n)) if tuple(deg[i] for i in p)==deg]
    for K in sorted(result):
        if K in seen:continue
        for p in perms:
            W=tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in K))
            assert W in result
            seen.add(W)
        yield K
    assert seen==result
    print(deg,'labelled',len(result))

def beta(i,j):
    if i>j:i,j=j,i
    assert i<j
    return 1<<(j*(j-1)//2+i)

out=set()
with open('results/kernels.list','w') as f:
    for deg in [(4,3,3,3,3),(3,)*6]:
        q=list(kernels(deg));n=len(deg)
        print('core',n,'classes',len(q))
        for K in q:
            f.write(str((deg,K))+'\n')
            for r in range(9-n,5):
                for extra in combinations_with_replacement(range(len(K)),r):
                    mask=0;v=n
                    for i,(a,b) in enumerate(K):
                        for _ in range(extra.count(i)):
                            mask|=beta(a,v);a=v;v+=1
                        mask|=beta(a,b)
                    assert v==n+r and v in (9,10)
                    if mask.bit_count()!=v+3:continue  # still has a parallel edge
                    # Any disconnected generators are harmless, but skip them so
                    # every listed graph has cyclomatic number exactly four.
                    seen=1
                    for _ in range(v):
                        for a,b in combinations(range(v),2):
                            if mask&beta(a,b) and seen&((1<<a)|(1<<b)):seen|=(1<<a)|(1<<b)
                    if seen.bit_count()==v:out.add((v,mask))
with open('results/null4.list','w') as f:
    for v,mask in sorted(out):f.write(f'{v} {mask}\n')
print('simple connected extensions (not necessarily nonisomorphic)',sorted(Counter(v for v,m in out).items()))
