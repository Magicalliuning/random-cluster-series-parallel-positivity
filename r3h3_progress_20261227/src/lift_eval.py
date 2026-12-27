"""Uniform-weight check on the two 8-module graphs from lift.py.
Glue by explicit shared vertex names. At most 2 vertices are shared per
step, hence at most one surplus cycle for a gluing. Integer arithmetic."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
from math import comb
from decimal import Decimal,getcontext
import json,sys,struct,time,hashlib
from readlaw import grid,ratio,poly_eval
sys.set_int_max_str_digits(250000)
getcontext().prec=25
R=Path('results')
def sci(x):return f'{Decimal(x.numerator)/Decimal(x.denominator):.15E}'
def partition(vertices,edges,keep):
    p={x:x for x in vertices};nu=0
    def f(x):
        while p[x]!=x:p[x]=p[p[x]];x=p[x]
        return x
    for a,b in edges:
        x,y=f(a),f(b)
        if x==y:nu+=1
        else:p[x]=y
    key={};return tuple(key.setdefault(f(x),len(key)) for x in keep),nu

def skeleton(names,part):
    first={};out=[]
    for i,j in zip(names,part):
        if j in first:out.append((first[j],i))
        else:first[j]=i
    return out

def readmodule(name,r,g):
    n=g['n'];m=g['m']
    f=open(R/f'{name}.module{r}');ports=tuple(map(int,next(f).split()))
    assert len(ports)==2*r
    P=defaultdict(dict)
    for s in f:
        a,k,h,c=map(int,s.split());part=tuple(a>>(2*i)&3 for i in range(2*r))
        assert (k,h) not in P[part];P[part][k,h]=c
    # Restore the deleted edges. This must reproduce the original Z exactly.
    G=Counter()
    for part,p in P.items():
        for mask in range(1<<r):
            E=[ports[2*i:2*i+2] for i in range(r) if mask>>i&1]
            _,x=partition(ports,skeleton(ports,part)+E,[])
            for (k,h),c in p.items():G[k+len(E),h+x]+=c
    base=struct.unpack('<1280Q',open(f'laws/{name}.bin','rb').read(10240))
    assert G=={(i%64,i//64):c for i,c in enumerate(base) if c}
    return ports,P

class Model:
    def __init__(self,name):
        self.name=name
        g=json.loads(Path(f'data/{name}.json').read_text())
        lift=json.loads((R/f'lift_{name}.json').read_text())
        n=g['n'];m=g['m'];self.n=8*n;self.m=8*m;self.H=self.m-self.n+1
        e=lift['external_edges'];M=lift['marks'];self.marks=M
        assert lift['n']==self.n and lift['m']==self.m and len(e)==12
        modules={r:readmodule(name,r,g) for r in (1,2)}
        self.steps=[];live=();states=[()];count=0;self.cache=[]
        expected=set(tuple(sorted(h)) for h in e)
        for i in range(8):
            r=1 if i in (0,1,6,7) else 2
            ports,P=modules[r];ports=tuple(x+i*n for x in ports)
            removed={tuple(sorted(ports[2*j:2*j+2])) for j in range(r)}
            expected.update((x+i*n,y+i*n) for x,y in g['edges'] if (x+i*n,y+i*n) not in removed)
            incoming=[];outgoing=[]
            for x,y in e:
                if x>y:x,y=y,x
                if x//n==i:outgoing.append(x)
                if y//n==i:incoming.append((x,y))
            assert set(ports)==set(outgoing+[y for x,y in incoming])
            prev=[x for x,y in incoming];marks=[x for x in M if x//n==i]
            assert set(marks)<=set(ports) and len(prev) in (0,2)
            keys=tuple(sorted(set(prev+outgoing+marks)))
            loc=defaultdict(Counter)
            for h,p in P.items():
                for z in range(1<<len(prev)):
                    take=[u for j,u in enumerate(incoming) if z>>j&1]
                    v,c=partition(set(ports)|set(prev),skeleton(ports,h)+take,keys)
                    assert not c
                    for (k,l),w in p.items():loc[v][k+len(take),l]+=w
            atlas=list(loc)
            new=tuple(sorted((set(live)-set(prev))|set(outgoing+marks)|{x for x in M if x//n<i}))
            assert set(live)&set(keys)==set(prev)
            dst={};trans=[];by={};capacity=int(i>=3)
            for index,state in enumerate(states):
                raw=defaultdict(list);A=skeleton(live,state)
                for j,v in enumerate(atlas):
                    key,c=partition(set(live)|set(keys),A+skeleton(keys,v),new)
                    assert c<=capacity
                    y=dst.setdefault(key,len(dst))
                    raw[y,c].append(j)
                for (y,c),ids in raw.items():
                    h=by.setdefault((tuple(ids),c),len(by))
                    trans.append((index,y,h))
            ms=m-r+len(prev);hs=m-r-n+1
            laws=[loc[a] for a in atlas]
            assert sum(sum(t.values()) for t in laws)==2**ms
            for k in range(ms+1):
                assert sum(v for t in laws for (a,b),v in t.items() if a==k)==comb(ms,k)
            self.steps.append((ms,hs,capacity,len(dst),laws,list(by),trans))
            count+=len(trans);states=list(dst);live=new
        assert expected=={tuple(sorted(h)) for h in lift['edges']}
        assert list(live)==M and sum(s[0] for s in self.steps)==self.m
        assert sum(s[1]+s[2] for s in self.steps)==self.H
        self.cls=[int(a==b)+2*int(c==d) for a,b,c,d in states]
        print(name,'sizes',[(v[3],len(v[-1])) for v in self.steps],'transitions',count,flush=True)
    def evaluate(self,q,t=None):
        # If t=None, encode every t coefficient as a separate integer digit.
        a,b=q.as_integer_ratio();width=(self.m+self.H*(b-1).bit_length()+8)//8
        if t is None:B=1<<(width*8)
        z=[1]
        for ms,hs,cap,nstates,laws,patterns,trans in self.steps:
            if t is None:
                qt=[a**h*b**(hs-h) for h in range(hs+1)]
                terms=[sum((v*qt[h])<<(8*width*k) for (k,h),v in p.items()) for p in laws]
            else:
                c,d=t.as_integer_ratio()
                qt=[a**h*b**(hs-h) for h in range(hs+1)]
                tt=[c**k*d**(ms-k) for k in range(ms+1)]
                terms=[sum(v*qt[h]*tt[k] for (k,h),v in p.items()) for p in laws]
            w=[sum(terms[j] for j in ids)*(a if c else 1)*(b if cap>c else 1) for ids,c in patterns]
            out=[0]*nstates
            for i,j,h in trans:out[j]+=z[i]*w[h]
            z=out
        vals=[0]*4
        for r,u in zip(self.cls,z):vals[r]+=u
        if t is not None:return vals
        def digits(p,w,m):
            bb=p.to_bytes(w*(m+1),'little')
            return [int.from_bytes(bb[j:j+w],'little') for j in range(0,len(bb),w)]
        polys=[digits(p,width,self.m) for p in vals]
        Z=[sum(row) for row in zip(*polys)]
        assert Z[0]==b**self.H and Z[self.m]==a**self.H
        assert all(0<=v<=comb(self.m,k)*b**self.H for k,v in enumerate(Z))
        def wide(P):
            return int.from_bytes(b''.join(i.to_bytes(2*width,'little') for i in P),'little')
        u,v,r,s=map(wide,polys)
        A=u*s-v*r
        # Decode balanced digits, with a whole extra bit for the sign.
        ret=[];mod=B*B
        for j in range(2*self.m+1):
            A,d=divmod(A,mod)
            if d>=mod//2:d-=mod;A+=1
            assert abs(d)<=comb(2*self.m,j)*b**(2*self.H)
            ret.append(d)
        assert A==0
        return polys,ret
    def high(self,J=12):
        width=comb(self.m,J).bit_length()+1;mask=(1<<width)-1
        def unpack(r):return {i:(r>>(width*i))&mask for i in range(J+1) if (r>>(width*i))&mask}
        z=[[1]+[0]*J]
        for ms,hs,cap,nstates,laws,patterns,trans in self.steps:
            terms=[[0]*(J+1) for _ in laws]
            for P,row in zip(laws,terms):
                for (k,l),v in P.items():
                    if ms-k<=J:
                        assert 0<=hs-l<=ms-k
                        row[ms-k]+=v<<((hs-l)*width)
            w=[]
            for ids,c in patterns:
                v=[(sum(terms[i][j] for i in ids)<<(width*(cap-c))) for j in range(J+1)]
                w.append([(i,a) for i,a in enumerate(v) if a])
            dst=[[0]*(J+1) for _ in range(nstates)]
            for i,j,h in trans:
                for v,x in enumerate(z[i]):
                    if not x:continue
                    for k,y in w[h]:
                        if k+v>J:break
                        dst[j][k+v]+=x*y
            z=dst
        Z=[[0]*(J+1) for _ in range(4)]
        for r,u in zip(self.cls,z):
            for k,v in enumerate(u):Z[r][k]+=v
        A=[[unpack(v) for v in row] for row in Z]
        for j in range(J+1):
            assert sum(sum(row[j].values()) for row in A)==comb(self.m,j)
            assert all((row[j]>>(width*(j+1)))==0 for row in Z)
        out=[]
        for b in range(J+1):
            W=Counter()
            for j in range(b+1):
                for p,r,s in [(0,3,1),(1,2,-1)]:
                    for u,x in A[p][j].items():
                        for v,y in A[r][b-j].items():W[b-u-v]+=s*x*y
            out.append({j:v for j,v in sorted(W.items()) if v})
        assert all(not x for x in out[:6]) and list(out[6])==[1]
        return out

def go(name,mode):
    start=time.process_time()
    M=Model(name);tb=grid()
    if mode=='high':
        r=M.high()
        print(name,'HIGH',r,'cpu',round(time.process_time()-start,3),flush=True)
        (R/f'lift_{name}.high.json').write_text(json.dumps(r,indent=2)+'\n')
    elif mode=='grid':
        wins=[None,None];values=[]
        for i,(q,t) in enumerate(tb):
            z=M.evaluate(q,t);v=ratio(z)
            if v<=0:raise RuntimeError(f'ALERT {name} {q} {t} {v}')
            d=int(not q)
            if wins[d] is None or v<wins[d][0]:wins[d]=(v,i,q,t,z)
            values.append((i,str(q),str(t),sci(v)))
            if i%100==0:print(name,'grid',i,'cpu',round(time.process_time()-start,2),flush=True)
        out=[]
        for v,i,q,t,z in wins:
            out.append(dict(value=str(v),gid=i,q=str(q),t=str(t),decimal=sci(v),scaled_Z00_Z10_Z01_Z11=z))
        (R/f'lift_{name}.grid.json').write_text(json.dumps(dict(
             name=name,n=M.n,m=M.m,marks=M.marks,count=len(tb),minima=out,
             values=values),indent=1)+'\n')
        print(name,'grid DONE',len(tb),[x['decimal'] for x in out],'cpu',round(time.process_time()-start,2),flush=True)
    elif mode=='polys':
        for q in [F(0),F(1,2),F(1,4)]:
            p,d=M.evaluate(q)
            support=[k for k,x in enumerate(d) if x]
            assert support
            pos=sum(x>0 for x in d);neg=sum(x<0 for x in d)
            t1=list(map(sum,p))
            assert M.evaluate(q,F(1))==t1 and sum(d)==t1[0]*t1[3]-t1[1]*t1[2]
            for t in (F(2),F(1,3),F(100)):
                z=M.evaluate(q,t)
                assert all(v==sum(h*t.numerator**i*t.denominator**(M.m-i) for i,h in enumerate(row)) for row,v in zip(p,z))
                if ratio(z)<=0:raise RuntimeError(f'ALERT {name} {q} {t}')
            assert support[-1]==(2*M.m-6 if q else 2*M.n-3)
            result=dict(q=str(q),terms=pos+neg,negative=neg,denominator=q.denominator**(2*M.H),
                        first=support[0],last=support[-1],determinant_coefficients=d,
                        Z00_Z10_Z01_Z11=p,t1=str(ratio(t1)))
            (R/f'lift_{name}.q{q.numerator}_{q.denominator}.json').write_text(json.dumps(result)+'\n')
            print(name,'polynomial q',q,'positive',pos,'negative',neg,'first/last',support[0],support[-1],'cpu',round(time.process_time()-start,2),flush=True)
    else:raise SystemExit(mode)
if __name__=='__main__':
    for a in sys.argv[2:]:go(a,sys.argv[1])
