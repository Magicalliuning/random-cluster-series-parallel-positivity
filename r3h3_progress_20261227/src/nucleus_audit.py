"""Check the transfer tables, extract exact low-activity certificates.
The standalone sign certificates use the integer inuc tables only.
Optional exact reruns on smaller orders compute all nine coefficients."""
from math import comb
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as F
from readlaw import grid
import sys,json
if not __debug__:raise RuntimeError('assertions required')
D=Path('data');R=Path('results')
def dec(x):
    from decimal import Decimal,localcontext
    with localcontext() as ctx:
        ctx.prec=12
        return f'{Decimal(x.numerator)/Decimal(x.denominator):.10E}'
def binary(w):
    assert 0<=w<255<<23
    h,m=divmod(w,1<<23)
    return (m+((1<<23) if h else 0))*F(2)**(max(1,h)-150)
def unpack(w):
    if not w:return F(0)
    h,m=divmod(w,1<<24)
    assert 0<h<255 and 65536<=m<1<<24
    return m*F(256)**(h-128)
def raw(name,g):
    data=(R/f'{name}.nuc10').read_text().splitlines()
    t,*s=data[0].split();n,d,ph,mx,peak,num=map(int,s)
    assert t==name and n==g['n'] and d==10 and (ph-1)*121<21*(1<<23)<=ph*121
    order=list(map(int,data[1].split()));assert sorted(order)==list(range(n))
    frozen=set(map(int,data[2].split()))
    assert 1<<len(frozen)==num and len(data)==4+num
    E=g['edges'];assert len(E)==g['m'] and all(0<=j<len(E) for j in frozen)
    pos={v:i for i,v in enumerate(order)}
    cw=[];act=[]
    for k in range(n):
        live={j for j,(a,b) in enumerate(E) if (pos[a]<=k)!=(pos[b]<=k)}
        cw.append(len(live));act.append(len(live-frozen))
    assert max(cw)==mx and max(act)==peak
    table=[]
    for i,x in enumerate(data[3:]):
        j,*words=x.split()
        assert j==('sum' if i==num else str(i)) and len(words)==5
        table.append([binary(int(y)) for y in words])
    assert all(sum(z[k] for z in table[:-1])<=table[-1][k] for k in range(5))
    return order,peak,num,mx,table
def integer(path,name,peak,num,fp):
    data=path.read_text().splitlines()
    a,p,h,k=data[0].split();p=int(p)
    assert a==name and h==str(peak) and k==str(num) and len(data)==num+2
    assert path.name==name+'.inuc'+str(p) and 0<p<=128
    vals=[]
    for i,row in enumerate(data[1:]):
        j,*w=row.split()
        assert j==('sum' if i==num else str(i)) and len(w)==9 and not any(map(int,w[1::2]))
        vals.append([unpack(int(x)) for x in w[::2]])
    assert all(sum(row[j] for row in vals[:-1])<=vals[-1][j] for j in range(5))
    assert vals[-1][0]>=1 and all(v>0 for v in vals[-1])
    if p>=45:
        # Same frozen edge IDs. The arithmetic upper bounds need not be
        # ordered a priori, check the directly observed ordering by slice.
        for j in range(num+1):
            assert fp[j][4]<=vals[j][4],(path,j,fp[j][4],vals[j][4])
    return p,vals[-1]
def exact(g,order,p):
    # Global selected-edge subsets, integer numerator under common
    # denominator 256^(all edges introduced), no bit packing or rounding.
    edges=g['edges'];inc=[[] for v in order]
    for j,(u,v) in enumerate(edges):
        inc[u].append(j);inc[v].append(j)
    pos={v:i for i,v in enumerate(order)}
    A={(0,0):1};e=0;ops=0
    for i,v in enumerate(order):
        old=sum(1<<j for j in inc[v] if min(pos[t] for t in edges[j])<i)
        new=[1<<j for j in inc[v] if min(pos[t] for t in edges[j])==i]
        e+=len(new);Z=defaultdict(int)
        trans=[[] for a in range(4)]
        for b in range(1<<len(new)):
            o=sum(z for j,z in enumerate(new) if b>>j&1)
            h=b.bit_count()
            weight=p**h*256**(len(new)-h)
            for a in range(4-len(new)):
                if a+h!=1:trans[a].append((o,int(a+h==3),weight))
        for (key,deg),mass in A.items():
            k=key&old;z=key^k
            for o,dx,w in trans[k.bit_count()]:
                if deg+dx>8:continue
                Z[z|o,deg+dx]+=w*mass;ops+=1
        A=Z
    assert e==g['m'] and all(not key and not deg%2 for key,deg in A)
    P=[F(A[0,h],256**e) for h in range(0,9,2)]
    return P,ops
def stats(name,verify=False):
    g=json.loads((D/f'{name}.json').read_text())
    n,m,h=g['n'],g['m'],g['girth'];total=g['quads']
    order,peak,num,mx,fp=raw(name,g)
    files=sorted((R).glob(f'{name}.inuc*'))
    assert files
    inp=dict(integer(f,name,peak,num,fp) for f in files)
    assert 45 in inp
    if verify:
        assert n<=54
        z,ops=exact(g,order,45);assert all(0<z[i]<=inp[45][i] for i in range(5))
        cap=fp[-1][4]
        assert cap<=inp[45][4]
        print('NUCLEUS_EXACT',name,'updates',ops,'upper_ratio',dec(inp[45][4]/z[4]),flush=True)
        (R/'controls'/f'{name}.nucleus_exact.json').write_text(json.dumps(dict(name=name,dyadic=45,values=list(map(str,z)),updates=ops),indent=2)+'\n')
        return
    rows=Counter()
    for line in open(R/f'{name}.low'):
        a,b,c,d,w,dist,L,T,*_=map(int,line.split());rows[L,T]+=w
    assert sum(rows.values())==total
    lows={i:min(t for j,t in rows if i==j) for i,t in rows}
    # Every core has at least this many edges, by the binary 5-space average.
    J=(31*h+15)//16
    assert min(lows)>0 and max(lows)<=J
    folder=R if n>36 else R/'controls'
    b=json.loads((folder/f'{name}.tail.json').read_text())['boundary_floor_by_size']
    assert len(b)==n
    # Number of length-one excursions is at most the number of induced chords.
    chords={L:(L+3-(int(b[L+1]) if L+1<n else 0))//2 for L in lows}
    assert all(0<=2*c<=L+3 for L,c in chords.items())
    def rho(t):return 1-1/(1+t)**2
    def positive(t,L):
        r=rho(t);c=chords[L]
        y=2*c+2*r*(L+3-2*c)
        power=-(-y.numerator//y.denominator)
        assert power<=L+3
        return lows[L]*t**L/(1+t)**(2*L+power)
    def gap(t):
        if rho(t)>F(1,2):return None
        ok=[(a[4]*(rho(t)*256/p)**J/2,p) for p,a in inp.items() if rho(t)*256<=p]
        if not ok:return None
        err,pt=min(ok)
        main,L=min((positive(t,L),L) for L in lows)
        return main-err,dict(t=str(t),p_num=pt,J=J,L=L,T=lows[L],positive=str(main),error=str(err),
                         ratio=str(err/main),lower=str(main-err))
    a=0;c=400001
    while c-a>1:
        k=(a+c)//2
        win=gap(F(k,1000000))
        if win and win[0]>0:a=k
        else:c=k
    limit=F(a,1000000);assert limit>=F(1,10)
    lb,top=gap(limit);assert lb>0
    _,d0=gap(F(1,10))
    bounds={}
    for k,(q,t) in enumerate(grid()):
        if t>limit:continue
        u,z=gap(t);assert 0<u<=F(1,4)
        bounds[k]=str(u)
    out=dict(name=name,girth=h,paired=total,cutwidth=mx,active=peak,batches=num,J=J,
        integer_majorants={p:list(map(str,weights)) for p,weights in inp.items()},
        lower_T=lows,chords=chords,limit=str(limit),at_limit=top,one_tenth=d0,bounds=bounds,
        directed_32_note='secondary upward check only',directed_32=str(fp[-1][4]))
    (folder/f'{name}.nucleus.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('LOW_RANK5',name,'cutwidth',mx,'slices',num,'limit',limit,'t=1/10 err/main',dec(F(d0['ratio'])),
          'bound',dec(F(d0['lower'])),'grid',len(bounds),flush=True)
if __name__=='__main__':
    args=sys.argv[1:];verify=args[0]=='--verify'
    for x in args[int(verify):]:stats(x,verify)
