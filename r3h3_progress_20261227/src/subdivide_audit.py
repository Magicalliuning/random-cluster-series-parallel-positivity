"""Independent Heawood subdivision oracle. Process split edges themselves.
No subset table, interpolation, or macro-edge substitutions are used."""
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb
import sys, json, time
from fractions import Fraction as F
R=Path('results');D=Path('data')
G=json.loads((D/'Heawood.json').read_text())
n=G['n'];E=list(map(tuple,G['edges']))
m=len(E);H=m-n+1
assert (n,m,H)==(14,21,8)
group=[]
for s in open(D/'Heawood.aut'):
    p=list(map(int,s.split()))
    assert sorted(p)==list(range(n))
    ex=[E.index(tuple(sorted((p[i],p[j]))))+n for i,j in E]
    assert sorted(ex)==list(range(n,n+m))
    group.append(p+ex)
assert len(group)==len(set(map(tuple,group)))==336
one=[bytes([i]) for i in range(19)]
def build(q):
    marks=[];segments=[];v=n
    omitted=Counter(i-n for i in q if i>=n)
    for i in q:
        if i<n:marks.append(i)
        else:marks.append(v);v+=1
    j=n;h=0
    for i,(u,w) in enumerate(E):
        a=omitted[i]
        if not a:
            segments.append((u,w,(-1),i))
        else:
            chain=[u]+list(range(j,j+a))+[w];j+=a
            for x,y in zip(chain,chain[1:]):segments.append((x,y,h,i));h+=1
    assert j==v and len(segments)==v+H-1
    # Preserve a path's order but expose the macro-edges by later endpoint.
    segments.sort(key=lambda z:(E[z[3]][1],E[z[3]][0]))
    return marks,segments,v,h
def oracle(q):
    marks,edges,v,r=build(q)
    remain=Counter(x for e in edges for x in e[:2])
    s={bytes(range(v)):(1,1,1)}
    peak=1
    for u,w,j,ix in edges:
        forget=[]
        for a in (u,w):
            remain[a]-=1
            if not remain[a] and a not in marks:forget.append(a)
        t1,t2=(2,1) if j==-1 else (1+j%3,1+(j+1)%3)
        out={}
        for labels,wt in s.items():
            i,k=labels[u],labels[w]
            A,B,C=wt
            # Delete edge. Clear one q denominator on every edge.
            # Contract edge only if it merges distinct components, otherwise
            # the added edge increments cycle surplus by one.
            if i==k:
                rows=((labels,A,B*(2+t1),C*(4+t2)),)
            else:
                new=labels.replace(one[max(i,k)],one[min(i,k)])
                rows=((labels,A,2*B,4*C),(new,A,2*t1*B,4*t2*C))
            for b,X,Y,Z in rows:
                for a in forget:
                    z=b[a];b=b[:a]+one[18]+b[a+1:]
                    if z==a:
                        c=b.find(one[z])
                        if c!=-1:b=b.replace(one[z],one[c])
                old=out.get(b)
                if old:out[b]=(old[0]+X,old[1]+Y,old[2]+Z)
                else:out[b]=(X,Y,Z)
        s=out;peak=max(peak,len(s))
    assert len(s)<=15 and len(marks)==4
    values=[[0]*10 for j in range(3)]
    for part,wt in s.items():
        a,b,c,d=(part[v] for v in marks)
        x=[1]
        for u,v,w,z in ((a,b,c,d),(a,c,b,d),(a,d,c,b)):
            x.extend([u==v,w==z,u==v and w==z])
        for j,W in enumerate(wt):
            div=(1<<j)**(len(edges)-H)
            assert W%div==0
            for k,b in enumerate(x):
                if b:values[j][k]+=W//div
    for t in values:
        for j in range(3):
            A,B,C=t[1+3*j:4+3*j]
            assert 0<=C<=min(A,B) and A+B-C<=t[0]
            det=t[0]*C-A*B
            if det<0:raise ValueError(('ALERT',q,t[:10],j,det))
            assert det>0;t.append(det)
    return values,peak
def run(prefix,all_probes=True):
    start=time.process_time()
    items=[tuple(map(int,s.split())) for s in Path(prefix+'.tsv').read_text().splitlines()[1:]]
    witness={(i,j):v for i,j,*v in (list(map(int,s.split())) for s in open(prefix+'.probes'))}
    assert len(witness)==3*len(items)
    allq={q for q in combinations_with_replacement(range(n+m),4) if all(z>=n or q.count(z)==1 for z in q)}
    assert len(allq)==sum(comb(n,4-j)*comb(m+j-1,j) for j in range(5))
    counts=defaultdict(Counter);cumulative=Counter();top=0;checked=0
    for index,row in enumerate(items):
        assert len(row)==20 and row[0]==index
        q=row[1:5];mult,v,k,r,ter=row[5:10]
        assert v==n+sum(i>=n for i in q) and k==len({i for i in q if i>=n}) and r==v-n+k and ter==3**r
        images={tuple(sorted(p[i] for i in q)) for p in group}
        assert len(images)==mult and images<=allq
        allq-=images
        key=(v-n,k)
        nz=sum(row[10:19:3]);neg=sum(row[11:19:3]);bad=sum(row[12:19:3])
        assert min(row[10:19:3])>0 and bad==0 and row[-1]>0
        summary=dict(placements=mult,reps=1,paired=mult*3,segment_exponent_vectors=ter*3,
                     nonzero=nz,weighted_nonzero=mult*nz,rawneg=neg,unresolved=bad)
        cumulative.update(summary)
        if all_probes or not counts[key]:
            vals,peak=oracle(q);top=max(top,peak)
            for j in range(3):assert vals[j]==witness[index,j],(q,index,j,vals[j],witness[index,j])
            checked+=9
        counts[key].update(summary)
        if index%25==0:print('CHECK SUBDIVIDE',index,len(items),checked,'cpu',round(time.process_time()-start,2),flush=True)
    assert not allq
    labels={'interior%d_split%d'%k:v for k,v in sorted(counts.items())}
    out=dict(total=cumulative,grouped=labels,probes_checked=checked,peak=top,largest=max(w[-1] for w in items))
    Path(prefix+'.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('SUBDIVIDE_CHECK',dict(cumulative),'probes',checked,'peak',top,'cpu',round(time.process_time()-start,2),flush=True)
if __name__=='__main__':run(sys.argv[1],len(sys.argv)==2)
