from collections import Counter
from math import prod
def factor(v,r):
    if v<27:
        x=(v//9,v//3%3,v%3)
        return x[r],x[(r+1)%3]*3+x[(r+2)%3]
    d=(v-27)//9;j=(v-27)%9
    if d==r:return 3,j
    if d==(r+1)%3:return j%3,12+j//3
    return j//3,9+j%3
def orient(q):
    def pick(r):
        A=[factor(i,r) for i in q]
        c=[sum(x==v for x,y in A) for v in range(3)]
        return tuple(sorted(c,reverse=True)),A
    return min(map(pick,range(3)))
if __name__=='__main__':
    C=Counter();trip=set()
    for s in open('data/Gray.reps'):
        q=tuple(map(int,s.split()[:4]));c,a=orient(q);C[c]+=1
        if max(c)>2:
            for x,y in a:
                v=tuple(sorted(b for i,b in a if i==x))
                if len(v)>2:trip.add(v)
    print(C,'triples',len(trip),sorted(trip)[:25],flush=True)
    edge=[]
    for i in range(9):edge+=[(i,9+i//3),(i,12+i%3)]
    starts=Counter()
    for z in range(1,1<<15):
        S=z&-z
        while True:
            b=S
            for i,j in edge:
                if (S>>i)&1:b|=1<<j
                if (S>>j)&1:b|=1<<i
            b&=z
            if b==S:break
            S=b
        if S==z:starts[z]=(S.bit_count(),(S&511).bit_count())
    print('connected',len(starts),flush=True)
    n=0;work=0;d=0;uses=set()
    for i,(p,h) in starts.items():
        for j,(a,b) in starts.items():
            if not (j&i) and j<i:
                n+=1;work+=p*a*h*b;d+=h*b;uses.add(i|j)
    print('disjoint',n,'terms',d,'work',work,'unions',len(uses))
    V=[]
    for i in range(1<<15):
        if not i:V.append(0);continue
        V.append(sum(1 for j in starts if i&-i&j and (j&i)==j))
    print('partition recurrence terms',sum(V))
