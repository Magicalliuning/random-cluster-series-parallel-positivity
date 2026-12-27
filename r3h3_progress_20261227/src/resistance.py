"""Two-component extension and effective-resistance bounds for uniform z=qt.
Proof in THEORY.md. The only divisions are rational."""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
from minors import lap
from cluster import tau_table
from pathlib import Path
import json,sys

def horner(c,x):
    r=F(0)
    for a in reversed(c):r=r*x+a
    return r

def extra(n,sep):
    # Adding an edge between components gives a bridge. If the two
    # required components must remain distinct we forbid exactly their
    # direct links and still have all edges touching the other components.
    base=2 if sep else 1
    c=[F(1)]
    for k in range(base+1,n+1):
        minimum=(3*k+1)//2 if not sep else max(3,(3*(k-2)+1)//2)
        c.append(c[-1]*F(n-k+1,minimum))
        assert c[-1]<=comb(n-base,k-base)
    return c

class Resistance:
    def __init__(self,g,rows):
        self.n=n=g['n'];self.g=g['girth'];self.m=m=g['m']
        self.H=H=m-n+1
        adj=[set() for _ in range(n)]
        for u,v in g['edges']:adj[u].add(v);adj[v].add(u)
        tau,div,den,G=lap(adj)
        assert tau==div*den
        self.tau=tau
        self.upper={}
        self.max_product=F(0)
        self.min_ratio=F(1)
        self.max_res=F(0)
        self.points=[]
        @lru_cache(None)
        def R(i,j):
            return F(G[i][i]+G[j][j]-2*G[i][j],den)
        for (a,b,c,d),bound in rows:
            ra=R(a,b);rb=R(c,d)
            assert 0<bound<=min(ra,rb)
            prod=(ra-bound)*(rb-bound)
            self.max_res=max(self.max_res,ra,rb)
            self.max_product=max(self.max_product,prod)
            self.min_ratio=min(self.min_ratio,bound)
            self.upper[ra,rb]=min(self.upper.get((ra,rb),bound),bound)
            self.points.append((a,b,c,d,ra,rb,bound))
        # Pareto pruning of affine lines: f - c*(Ra-f)*(Rb-f), c>=0.
        self.lines=[]
        p=F(-1)
        for f,v in sorted((f,(a-f)*(b-f)) for (a,b),f in self.upper.items()):
            if v>p:self.lines.append((f,v));p=v
        self.extC=extra(n,False);self.extF=extra(n,True)
        T=tau_table(n,self.g,True);W=tau_table(n,self.g,False)
        self.Clo=[F(comb(H,j),comb(n-1+j,j)) for j in range(H+1)]
        self.Chi=[F(comb(H,j),W[j]) for j in range(H+1)]
        self.Fhi=[F(comb(H-2,j),T[j]) for j in range(H-1)]
    def write(self,path):
        with open(path,'w') as f:
            print('a b c d R_ab R_cd F2_lower_over_tau',file=f)
            for w in self.points:print(*w,file=f)
    @lru_cache(None)
    def bounds(self,x):
        return horner(self.Clo,x),horner(self.Chi,x),horner(self.Fhi,x)
    @lru_cache(None)
    def extension(self,t):
        return horner(self.extC,1/t),horner(self.extF,1/t)
    def margin(self,q,t):
        if t<1:return None
        x=q*t
        if x>10:return None
        lo,hi,fh=self.bounds(x);ec,ef=self.extension(t)
        s=1/t
        cost=(ef*fh)**2*s
        val=min(lo*f-cost*p for f,p in self.lines)
        if val<=0:return None
        return s*val/(hi*ec)**2
    def info(self):
        return dict(upper_resistance=str(self.max_res),lower_F2_tau=str(self.min_ratio),
                    max_product=str(self.max_product),lines=[[str(a),str(b)] for a,b in self.lines],
                    component_extension=list(map(str,self.extC)),separation_extension=list(map(str,self.extF)),
                    connected_lower=list(map(str,self.Clo)),connected_upper=list(map(str,self.Chi)),
                    two_component_upper=list(map(str,self.Fhi)))

def test(name):
    from readlaw import grid
    g=json.loads(Path(f'data/{name}.json').read_text())
    rows=[]
    with open(f'results/{name}.minors') as f:
        for s in f:
            x=list(map(int,s.split()[:10]));rows.append((tuple(x[:4]),F(x[9],x[5])))
    r=Resistance(g,rows);r.write(f'results/{name}.resistance')
    good=[i for i,(q,t) in enumerate(grid()) if r.margin(q,t)]
    old={int(s.split()[0]) for s in list(open(f'results/{name}.tail.grid'))[1:]}
    print('RESISTANCE',name,'groups',len(r.upper),'lines',len(r.lines),'ok',len(good),'new',len(set(good)-old),
          'first forest t',next(str(t) for q,t in grid() if not q and r.margin(q,t)),flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:test(x)
