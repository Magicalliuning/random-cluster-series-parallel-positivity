"""Independent checks for the flat archives. Run only in the WSL workdir."""
from pathlib import Path
import json, math, sys, time, os, itertools
from hashlib import sha256
from fractions import Fraction as F
from readlaw import laws, grid, ratio, poly_eval, quad
sys.path.insert(0,'original')
import verify_fraction as zero
sys.set_int_max_str_digits(100000)
root=Path("results")
def read(name):return json.loads(Path('data/'+name+'.json').read_text())
def reps(name):return [tuple(map(int,s.split())) for s in open('data/'+name+'.reps')]
def get(name,ids=None):
    index=root/(name+'.index')
    offsets=dict(tuple(map(int,s.split())) for s in open(index)) if index.exists() else None
    return laws('laws/'+name+'.bin',ids,offsets=offsets)
def distance(g):
    n=g['n'];v=[set() for _ in range(n)]
    for i,j in g['edges']:v[i].add(j);v[j].add(i)
    D=[]
    for i in range(n):
        b=[-1]*n;b[i]=0;q=[i]
        for t in q:
            for j in v[t]:
                if b[j]<0:b[j]=b[t]+1;q.append(j)
        assert min(b)>=0;D.append(b)
    return D

def iso():
    # Construct one isomorphism and re-address every single paired law.
    a='TutteCoxeter';b='Rand8_30';A=read(a);B=read(b);D=distance(A);E=distance(B)
    n=len(D)
    def visit(P):
        if len(P)==n:return P
        avail=set(range(n))-set(P.values())
        def ok(i,x):return all(D[i][j]==E[x][y] for j,y in P.items())
        t,i,good=min((len(v),i,v) for i in range(n) if i not in P for v in [[x for x in avail if ok(i,x)]])
        for x in good:
            r=visit({**P,i:x})
            if r:return r
    p=visit({});v=[p[i] for i in range(n)]
    assert sorted(v)==list(range(n))
    assert sorted(sorted([p[u],p[w]]) for u,w in A['edges'])==B['edges']
    R=reps(a);S=reps(b);M={}
    for l in open('data/'+b+'.aut'):
        z=list(map(int,l.split()))
        for rid,row in enumerate(S):
            h=tuple(z[x] for x in row[:4]);M[tuple(sorted(h))]=rid,h
    assert len(M)==math.comb(n,4)
    dest={i:(Z,L) for i,Z,L in get(b)}
    seen=set()
    for i,Z,L in get(a):
        image=[p[x] for x in R[i][:4]]
        j,h=M[tuple(sorted(image))]
        assert j not in seen and S[j][4]==R[i][4] and dest[j][0]==Z;seen.add(j)
        for r in range(3):
            u,w,c,d=quad(image,r);pos=h.index(u)^h.index(w);assert pos==h.index(c)^h.index(d)
            T=list(dest[j][1][pos-1])
            if h[0] not in (u,w):T[1],T[2]=T[2],T[1]
            assert L[r]==T
    assert len(seen)==len(R)==len(S)
    data=dict(source=a,destination=b,permutation=v,paired_polynomials_verified=3*len(R),paired=A['quads'])
    (root/'relabel.json').write_text(json.dumps(data,indent=2)+'\n')
    print('ISOMORPHISM',a,b,v,'paired_laws_equivalent',3*len(R),flush=True)

def packed(name):
    start=time.process_time();g=read(name);m=g['m'];n=g['n'];H=m-n+1;stride=2*m+1
    R=reps(name);low=[tuple(map(int,s.split())) for s in open(root/(name+'.low'))]
    high=[tuple(map(int,s.split())) for s in open(root/(name+'.high2'))]
    cert={(int(s[0]),int(s[1])):list(map(int,s[:15])) for l in list(open(root/(name+'.cert')))[1:] for s in [l.split()]}
    sha=sha256();num=0;count=0
    # Digit capacity 128 bits, strictly more than 2m+1 <= 109. If a
    # coefficient were negative, the lowest such coefficient would cause
    # a borrow with a digit >=2^128-2^(2m), caught by the size check.
    def enc(P):
        b=bytearray((H*stride+m+1)*16)
        for (k,h),w in P.items():
            i=16*(k+stride*h);b[i:i+16]=w.to_bytes(16,'little')
        return int.from_bytes(b,'little')
    for i,Z,L in get(name):
        for p,t in enumerate(L):
            z0,z1,z2,z3=map(enc,t)
            assert z0+z1+z2+z3==enc(Z)
            num+=1;count+=R[i][4]
            s=z0*z3-z1*z2;assert s>0
            b=s.to_bytes((2*H+1)*stride*16,'little')
            sha.update(i.to_bytes(4,'little')+bytes([p])+b)
            digits=[int.from_bytes(b[j:j+16],'little') for j in range(0,len(b),16)]
            assert max(digits)<=1<<(2*m)
            lo=low[3*i+p];hi=high[3*i+p]
            assert lo[:5]==hi[:5]==quad(R[i],p)+(R[i][4],)
            l,w=lo[6:8];K,B,N1,N2,br=hi[5:];C=cert[i,p]
            assert sum(digits[:stride])==C[13] and sum(digits[2*n-2:stride])==0
            assert digits[2*n-3]==Z[n-1,0]*t[0][n-2,0]==C[11]*C[12]
            for h in range(2*H+1):
                row=digits[h*stride:(h+1)*stride]
                assert sum(row[:l])==0 and row[l]==w*(h==0)
                assert sum(row[2*m-K+1:])==0 and row[2*m-K]==B*(h==2*H+1-K)
                assert row[2*m-K-1]==((2*m-K)*B+N1-br)*(h==2*H-K)+br*(h==2*H-K+1)
    assert count==g['quads'] and num==3*len(R)
    print('PACKED',name,'records',num,'paired',count,'sha256_digits',sha.hexdigest(),'cpu',round(time.process_time()-start,2),flush=True)

def fraction(name):
    g=read(name);n=g['n'];m=g['m'];H=m-n+1;R=reps(name)
    record=json.loads((root/(name+'.minimum.json')).read_text())['minima']['rc']
    marks=tuple(record['marks']);rid=record['id'];p=record['p']
    f=min(root.glob(name+'.'+str(rid)+'_w*.order'))
    E=[tuple(map(int,s.split())) for s in open(f)]
    assert sorted(sorted(e) for e in E)==g['edges'] and marks==quad(R[rid],p)
    # Only the elimination order is substituted. Arithmetic, state transitions,
    # terminal classification and q^n normalization remain the original ones.
    def schedule(N,edges,T):
        assert (N,edges,T)==(n,E,marks)
        degree=[3]*n;out=[]
        for i,(x,y) in enumerate(E):
            degree[x]-=1;degree[y]-=1
            out.append((i,x,y,[v for v in (x,y) if v not in T and not degree[v]]))
        assert not any(degree);return out
    zero.make_plan=schedule
    i,Z,L=next(get(name,{rid}))
    assert i==rid;logs=[]
    for q,t in [(F(record['q']),F(record['t'])),(F(0),F(1)),(F(1,4),F(2))]:
        start=time.process_time();w=q*t if q else t
        b=zero.exact_frontier_fraction(n,E,[w]*m,marks,q or None)
        scale=q**n if q else F(1)
        a=[u/scale for u in (b[3],b[1],b[2],b[0])]
        expected=[F(poly_eval(P,q,t,m,H),q.denominator**H*t.denominator**m) for P in L[p]]
        assert a==expected
        D=a[0]*a[3]-a[1]*a[2];cov=D/(sum(a)**2)
        assert D>0
        if q==F(record['q']) and t==F(record['t']):assert cov==F(record['value'])
        check=dict(graph=name,order=str(f),q=str(q),t=str(t),marks=marks,
                   Z00_Z10_Z01_Z11=list(map(str,a)),determinant=str(D),covariance=str(cov))
        def valid(row):
            t=list(map(F,row['Z00_Z10_Z01_Z11']))
            return t==expected and F(row['determinant'])==t[0]*t[3]-t[1]*t[2] and F(row['covariance'])==F(row['determinant'])/sum(t)**2
        assert valid(check)
        tampered={**check,'Z00_Z10_Z01_Z11':[str(a[0]+1),*map(str,a[1:])]}
        assert not valid(tampered)
        logs.append(check)
        print('FRACTION',name,q,t,'D_positive',D>0,'equal',a==expected,'changed_Z00_rejected',not valid(tampered),'cpu',round(time.process_time()-start,2),flush=True)
    (root/(name+'.fraction.json')).write_text(json.dumps(logs,indent=2)+'\n')
if __name__=='__main__':
    task=sys.argv[1]
    if task=='iso':iso()
    elif task in ('fraction','packed'):
        for name in sys.argv[2:]:globals()[task](name)
    else:raise SystemExit(2)
