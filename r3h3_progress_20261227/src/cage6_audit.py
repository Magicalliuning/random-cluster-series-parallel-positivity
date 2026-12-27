"""Independent isomorphism and labelled-mass test for the rooted cage search.
The signatures used during the search have no role in this certificate."""
if not __debug__:
    raise RuntimeError('assertions required')
from collections import Counter,deque
from math import factorial,comb
from pathlib import Path
import json,sys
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
from graphs import add
D=Path('data');R=Path('results')
def read(name):
    g=_load_strict_json((D/f'{name}.json').read_text())
    return sorted(tuple(e) for e in g['edges'])
def distances(n,E):
    assert n in (14,16,18,20,22) and len(E)==3*n//2 and len(set(E))==len(E)
    A=[set() for i in range(n)]
    for x,y in E:
        assert 0<=x<y<n
        A[x].add(y);A[y].add(x)
    assert all(len(v)==3 for v in A)
    out=[];g=n+1
    for x in range(n):
        order=[x];d=[n+1]*n;d[x]=0;pa=[-1]*n
        for v in order:
            for w in A[v]:
                if d[w]==n+1:
                    d[w]=d[v]+1;pa[w]=v;order.append(w)
                else:
                    assert abs(d[w]-d[v])==1
                    if w!=pa[v] and v!=pa[w]:g=min(g,d[v]+d[w]+1)
        assert len(order)==n
        out.append(d)
    assert g==6
    return out
def mappings(A,B,limit=False):
    n=len(A);bits=(1<<n)-1
    signatures=lambda C:[tuple(sorted(r)) for r in C]
    sa,sb=map(signatures,(A,B))
    if Counter(sa)!=Counter(sb):return []
    sets=[sum(1<<j for j in range(n) if sa[i]==sb[j]) for i in range(n)]
    shells=[[sum(1<<j for j in range(n) if B[i][j]==d) for d in range(n)] for i in range(n)]
    found=[]
    def rec(R):
        if limit and found:return
        fixed=0;choice=-1;size=n+1
        for i,v in enumerate(R):
            if not v:return
            if not v&(v-1):
                if fixed&v:return
                fixed|=v
            elif v.bit_count()<size:choice=i;size=v.bit_count()
        if choice<0:
            p=[v.bit_length()-1 for v in R]
            if all(A[i][j]==B[p[i]][p[j]] for i in range(n) for j in range(i)):found.append(p)
            return
        options=R[choice]&~fixed
        while options:
            b=options&-options;j=b.bit_length()-1;options-=b
            rec([v&shells[j][A[choice][i]] for i,v in enumerate(R)])
    rec(sets);return found
def run(n):
    h=n//2;r=h-7
    data=[s.split() for s in open(R/f'cages6_{n}.raw')]
    end=data.pop();assert end[0]=='MASS'
    ns,G,M,L,N,*counts=map(int,end[1:])
    assert ns==n and G==8*factorial(r) and sum(counts)==M and len(counts)==len(data)
    out=[];prior=[];balance=0
    originals={14:['Heawood'],16:['MobiusKantor'],18:['Pappus'],20:['Desargues','Rand6_20'],22:['Rand6_22']}
    refs={name:distances(n,read(name)) for name in originals[n]}
    for i,words in enumerate(data):
        assert words[:2]==['GRAPH',str(i)] and len(words)==2+h
        cols=list(map(int,words[2:]))
        assert all(0<=c<1<<h and c.bit_count()==3 for c in cols)
        E=[(a,b+h) for a,c in enumerate(cols) for b in range(h) if c>>b&1]
        d=distances(n,E)
        assert not any(mappings(d,B,True) for B in prior)
        prior.append(d)
        iso=[]
        for ref,refd in refs.items():
            iso=mappings(d,refd,True)
            if iso:break
        name=ref if iso else f'Cage6_{n}_{i:02d}'
        A=mappings(d,d);aut=len(A)
        assert aut and (3*n*G*G)%aut==0
        volume=3*n*G*G//aut
        balance+=volume
        if iso:
            perm=iso[0]
            assert sorted(tuple(sorted((perm[a],perm[b]))) for a,b in E)==read(ref)
        out.append(dict(id=i,name=name,aut=aut,rooted_labelings=volume,observed=counts[i],
                        excess=counts[i]-volume,ref_permutation=iso[0] if iso else None,edges=E))
    print('CAGE6_CHECK',n,'classes',len(data),'mass',M,'explained',balance,'unexplained',M-balance,
          'aut',[v['aut'] for v in out],flush=True)
    res=dict(n=n,all_labelings=M,explained=balance,exhaustive=(M==balance),
             residual_symmetries=G,leaves=L,nodes=N,classes=out)
    (R/f'cages6_{n}.json').write_text(json.dumps(res,indent=2,sort_keys=True)+'\n')
    assert set(refs)<=set(w['name'] for w in out)
    assert balance==M and all(z['excess']==0 for z in out)
    for w in out:
        if w['ref_permutation']:continue
        name=w['name']
        if (D/f'{name}.json').exists():assert read(name)==w['edges']
        else:add(name,n,w['edges'],6,'rooted_tree_completion')
if __name__=='__main__':
    for v in sys.argv[1:]:run(int(v))
