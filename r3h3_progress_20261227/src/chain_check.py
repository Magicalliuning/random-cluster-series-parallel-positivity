"""Structural and exact arithmetic regression checks for CHAINS.md."""
import itertools as it
from collections import Counter
from fractions import Fraction as F
from math import comb
from chain_audit import spectral
if not __debug__:raise RuntimeError("assertions required")

def metric():
    ed=lambda u,v:tuple(sorted((u,v)))
    cycle=lambda W:[ed(u,v) for u,v in zip(W,W[1:]+W[:1])]
    A=cycle([0,1,2,3]);B=cycle([4,5,6,7])
    M=cycle(list(range(8)))+[ed(u,u+4) for u in range(4)]
    C=[cycle([(j+i)%8 for i in (0,1,5,4)]) for j in range(4)]
    H=[cycle([(j+i)%8 for i in range(5)]) for j in range(8)]
    U=Counter(e for w in C*2+H for e in w)
    assert set(U)==set(M) and set(U.values())=={6}
    counts=Counter()
    for pi in it.permutations(range(4,8)):
        E=set(A+B+[(u,v) for u,v in enumerate(pi)])
        shared=sum(ed(pi[u],pi[v]) in B for u,v in A)
        counts[shared]+=1
        if shared==4:
            cover=[A,B]+[cycle([u,v,pi[v],pi[u]]) for u,v in A]
            assert Counter(e for w in cover for e in w)==Counter({e:2 for e in E})
        else:
            assert shared==2
            assert any(all(ed(p[u],p[v]) in E for u,v in M) for p in it.permutations(range(8)))
    assert counts=={4:8,2:16}
    print('METRIC_SKELETON',dict(counts),'Moebius ladder 6-fold edge cover by 16 cycles',flush=True)

def constants():
    for t,a,b,lam,G in [(F(1,10),19,10,F(3,4),4096),(F(1,5),3,2,F(41,50),4096),
                         (F(1,3),9,8,F(22,25),4096),(F(2,5),1,1,F(9,10),32768)]:
        p,w,actual=spectral(t)
        assert actual<=lam
        e=(8*G+2)//3
        assert 2*p*lam*(1+F(1,e+1))**20<F(9,10)
        # the 120th power clears 3, 6, 10, 2, 8
        H=(2*p*lam)**320*F(1,2**220)*((1+t)**2/t)**(120*a//b)
        assert 6*3*a<=5*8*b
        assert H<F(1,2)
        assert 20*120*3<2*G
        upper=20*9**5*(3*G)**20*(1+t)**4/lam**18
        assert upper*H**(G//120)<F(1,2)
        # Even a 2^(-g/120) bound is enough in the last case.
        print('CHAIN_CONSTANTS',t,a,b,'g>=',G,'120th power < 1/2',flush=True)
def operators():
    for t in (F(1,10),F(1,5),F(1,3),F(2,5)):
        p,c,lam=spectral(t);a=1/(2+t);d=t/(2+t)
        f=[F(1)]*3
        for k in range(1,65):
            f=[a*f[0]+a*c*f[1]+d*f[2],a*c*f[0]+a*f[1]+d*f[2],a*f[0]+a*f[1]+d*f[2]]
            assert f[0]==f[1] and a*(f[0]+f[1])+d*f[2]<=lam**k
        # Enumerate labels directly. When distinct mismatch sites are paired
        # by a third edge the count of paid edges is the number of hit pairs.
        for k in range(1,8):
            n=t.denominator;h=t.numerator
            S=[0]*(k+1);M=[0]*(k+1)
            for row in it.product((1,2,3),repeat=k+1):
                mismatch=[i for i in range(k) if not (row[i]&row[i+1])]
                w=h**row.count(3)*n**(k+1-row.count(3))
                S[len(mismatch)]+=w
                M[len({i//2 for i in mismatch})]+=w
            assert sum(S)==sum(M)==(2*n+h)**(k+1)
            assert sum(v*p**i for i,v in enumerate(M))<=sum(v*c**i for i,v in enumerate(S))<=lam**k*sum(S)
    print('CHAIN_OPERATOR 4 parameters, lengths 1..64, direct colour words and shared exits 1..7',flush=True)
def grouping():
    # Four core vertices of K4, three subdivided paths of different lengths,
    # and a chord from a separate block returning to the same vertex.
    paths=[[0,4,5,1],[0,6,2],[0,3],[1,2],[1,7,3],[2,3]]
    # Carry out the identity with forced double edges, including contractions
    # that create an identified pair or a returning path.
    marks=(0,1,2,3)
    def entry(n,E):
        p=list(range(n));r=n
        def root(a):
            while a!=p[a]:a=p[a]
            return a
        for a,b in E:
            a,b=root(a),root(b)
            if a!=b:p[a]=b;r-=1
        return r,int(root(marks[0])==root(marks[1])),int(root(marks[2])==root(marks[3]))
    cases=0;colors=0
    for parts in (paths,paths+[[3,8,9,3]]):
      n=1+max(max(z) for z in parts)
      for doubles in ([],[(0,2)],[(1,3),(2,3)]):
        # May add a parallel edge in the quotient test, allowed by the identity.
        groups=Counter();expect=Counter()
        links=[list(zip(v,v[1:])) for v in parts]
        lengths=[len(e) for e in links];m=sum(lengths)
        for word in range(1<<m):
            R=doubles.copy();B=doubles.copy();j=0;k=0
            for i,P in enumerate(links):
                z=(word>>j)&((1<<len(P))-1)
                if z and z+1!=1<<len(P):k|=1<<i
                for bit,e in enumerate(P):(R if z>>bit&1 else B).append(e)
                j+=len(P)
            u,x,y=entry(n,R);v,w,z=entry(n,B)
            groups[k,u+v]+=(x-w)*(y-z);colors+=1
        for pattern in it.product((0,1,2),repeat=len(parts)):
            A=doubles.copy();B=doubles.copy();k=0;factor=1;power=0
            for i,(P,r) in enumerate(zip(parts,pattern)):
                b=len(P)-1
                if r==2:
                    factor*=2**b-2;k|=1<<i;power+=b-2
                else:
                    (A if r==1 else B).append((P[0],P[-1]));power+=b-1
            if not factor:continue
            u,x,y=entry(4,A);v,w,z=entry(4,B)
            expect[k,u+v+power]+=factor*(x-w)*(y-z)
        assert groups==expect;cases+=1
    print('PATH_GROUPING',cases,'cases',colors,'ordered colourings, all flag and component coefficients equal',flush=True)
if __name__=='__main__':
    metric();constants();operators();grouping()
