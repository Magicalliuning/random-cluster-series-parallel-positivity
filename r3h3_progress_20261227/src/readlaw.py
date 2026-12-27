"""Independent reader. Decode the little-endian coefficient archive with exact Python integers."""
from pathlib import Path
from struct import Struct
from hashlib import sha256
from fractions import Fraction as F
from collections import Counter
import json, sys, math

def laws(path,chosen=None,raw=False,offsets=None):
    with open(path,'rb') as f:
        h=Struct('<1280Q');m=Struct('<IIIIQ')
        Z={ (i%64,i//64):x for i,x in enumerate(h.unpack(f.read(h.size))) if x}
        seeks=iter([offsets[i] for i in sorted(chosen)]) if offsets is not None and chosen is not None else None
        while True:
            if seeks is not None:
                where=next(seeks,None)
                if where is None:break
                f.seek(where)
            b=f.read(m.size)
            if not b:break
            rid,width,peak,nodes,work=m.unpack(b)
            start=f.tell()
            n=len(Z)*9
            data=bytearray()
            while n:
                r=f.read(n)
                assert len(r)==n
                data+=r
                n=sum(t>=128 for t in r)
            if chosen is not None and rid not in chosen:continue
            if raw:yield rid,Z,data;continue
            it=iter(data)
            def integer():
                v=k=0
                while True:
                    c=next(it);v+=(c&127)<<k
                    if c<128:return v
                    k+=7
            law=[]
            for a in range(3):
                rel=[{i:integer() for i in Z} for c in range(3)]
                zero={i:Z[i]-sum(p[i] for p in rel) for i in Z}
                assert min(zero.values())>=0
                law.append([{i:w for i,w in p.items() if w} for p in [zero]+rel])
            assert next(it,None) is None
            yield rid,Z,law

def poly_eval(p,q,t,m,H):
    """Return numerator for common denominator q.denominator^H t.denominator^m."""
    A,B=q.as_integer_ratio();C,D=t.as_integer_ratio()
    X=[pow(A,k)*pow(B,H-k) for k in range(H+1)]
    Y=[pow(C,k)*pow(D,m-k) for k in range(m+1)]
    return sum(c*Y[k]*X[h] for (k,h),c in p.items())

def ratio(z):
    return F(z[0]*z[3]-z[1]*z[2],sum(z)**2)

def grid():
    out=[]
    for s in open('data/grid.txt'):
        i,a,b,c,d=map(int,s.split());assert i==len(out)
        out.append((F(a,b),F(c,d)))
    return out

def quad(rep,p):
    a,b,c,d=rep[:4]
    return [(a,b,c,d),(a,c,b,d),(a,d,c,b)][p]

def compare(name,folder1='laws',folder2='check'):
    def read(fn):
        out={};z=None
        for i,z,data in laws(f'{fn}/{name}.bin',raw=True):
            assert i not in out;out[i]=sha256(data).hexdigest()
        return z,out
    a=read(folder1);b=read(folder2)
    assert a==b,(name,len(a[1]),len(b[1]))
    print(name,'identical law hashes',len(a[1]),flush=True)

if __name__=='__main__':
    for x in sys.argv[1:]:compare(x)
