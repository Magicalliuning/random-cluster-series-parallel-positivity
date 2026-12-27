"""Residual high-t cells on an edge-transitive graph, using only integer lower bounds."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
from readlaw import grid
if not __debug__:raise RuntimeError("assertions required")
D=Path("data");R=Path("results");T=grid()
g=json.loads((D/'Foster.json').read_text());n=g['n'];m=g['m']
E=[tuple(sorted(e)) for e in g['edges']];assert len(set(E))==m==135 and n==90
adj=[{} for v in range(n)]
for i,(x,y) in enumerate(E):adj[x][y]=adj[y][x]=i
assert all(len(a)==3 for a in adj)
orbit=set()
for s in open(D/'Foster.aut'):
    a=list(map(int,s.split()));assert sorted(a)==list(range(n))
    image=[tuple(sorted((a[x],a[y]))) for x,y in E]
    assert set(image)==set(E);orbit.add(image[0])
assert orbit==set(E)
Z=1<<110
def tree(U):
    assert 0<U<1<<n
    seen=U&-U;stack=[seen.bit_length()-1];edges=0;cut=0
    while stack:
        x=stack.pop()
        for y,i in adj[x].items():
            if not U>>y&1:cut+=1
            elif not seen>>y&1:
                seen|=1<<y;stack.append(y);edges|=1<<i
    assert seen==U and edges.bit_count()+1==U.bit_count()
    return cut,edges
def dist(a,b):
    V={a};d=0
    while b not in V:
        W=V|{y for x in V for y in adj[x]};assert W!=V
        V=W;d+=1
    return d
def below(x):return x.numerator*Z//x.denominator
def candidates(idx):
    a,b,c,d,w=marks[idx]
    out=[set(),set()]
    for sw,P,Q in arms[idx]:
        assert not P&Q and P>>a&1 and Q>>b&1 and P>>(d if sw else c)&1 and Q>>(c if sw else d)&1
        i,x=tree(P);j,y=tree(Q)
        out[sw].add((min(i,j),(x|y).bit_count(),x|y))
    return [sorted(u) for u in out]
def evaluate(A,q,t):
    if not A:return 0
    x=q*t;r=x/(1+x);W=lambda k:((1+x)**k-1)/x
    h=t*(1+x)**2/(1+t*W(3))
    assert 0<r<=h<1
    forest=0;c=list(range(n))
    for k,l,s in A:
        while s:
            e=s&-s;s-=e
            if e&forest:continue
            a,b=E[e.bit_length()-1];u,v=c[a],c[b]
            if u!=v:
                c=[u if i==v else i for i in c];forest|=e
    def code(s):return ((s&forest).bit_count(),(s&~forest).bit_count())
    p={(i,j):h**i*r**j for i in range(19) for j in range(19-i)}
    fail={u:below(1-v) for u,v in p.items()}
    val=0
    for i,(k,l,s) in enumerate(A):
        a=below(t*p[code(s)]/(1+t*W(k)))
        for _,_,z in A[:i]:a=a*fail[code(z&~s)]//Z
        val+=a
    return val
marks={}
for i,s in enumerate(open(D/'Foster.reps')):
    a,b,c,d,w=map(int,s.split())
    for j,quad in enumerate(((a,b,c,d),(a,c,b,d),(a,d,c,b))):marks[3*i+j]=(*quad,w)
select={146,149,150};missing={};arms=defaultdict(list)
for s in list(open(R/'Foster.witness'))[1:]:
    i,num,wt,small,h=s.split();i=int(i)
    if i not in select:continue
    bits=int.from_bytes(bytes.fromhex(h),'little')
    missing[i]=[j for j in marks if not bits>>j&1]
    assert sum(marks[j][4] for j in missing[i])==g['quads']-int(wt)
assert missing=={146:[75],149:[75],150:[3,27,75]}
wanted={u for a in missing.values() for u in a}
for s in open(R/'Foster.arms'):
    i,j,a,b,c,d=map(int,s.split())
    if i in wanted:arms[i].append((j,(a<<64)|b,(c<<64)|d))
result=[]
for i in sorted(missing):
    q,t=T[i]
    for j in missing[i]:
        a,b,c,d,w=marks[j];l1=dist(a,b);l2=dist(c,d)
        A,B=candidates(j);u,v=evaluate(A,q,t),evaluate(B,q,t)
        cost=F(l1*l2*(n-1)**2,m*m)/t
        margin=(F(u+v,Z)-cost)/t
        print('FOSTER',i,j,len(A),len(B),str(F(u+v,Z)/cost)[:148],(F(u+v,Z)*10000//cost),flush=True)
        result.append(dict(gid=i,q=str(q),t=str(t),index=j,marks=[a,b,c,d],weight=w,
               distances=[l1,l2],orientation_units=[u,v],unit=Z,cost=str(cost),lower=str(margin)))
assert len(result)==5 and sum(u['weight'] for u in result)==1350
assert all(F(u['lower'])>0 for u in result)
(R/'Foster.residual.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print('RESIDUAL_OK',min(F(u['lower']) for u in result))
