// Exact evaluation for Gray via S3 x S3 x C2 orbits of the 9 common lines.
// Each of the three layers is a subdivision of K3,3.  Work over odd rings,
// denominator checks in inverse().  No floating point enters a weight.
#include "graph.hpp"
#include <ctime>
#include <unordered_set>
#include <tuple>
#include <functional>
using W=uint64_t;
using L=__uint128_t;
constexpr int SHIFT=46;
constexpr W BASE=W(1)<<SHIFT, MASK=BASE-1;
W gap,mod,q,z;
inline W red(L a){
    W r=(W(a)&MASK)+W(a>>SHIFT)*gap;
    r=(r&MASK)+(r>>SHIFT)*gap;
    return r>=mod?r-mod:r;
}
inline W add(W a,W b){W r=a+b;return r>=mod?r-mod:r;}
inline W sub(W a,W b){return a<b?a+mod-b:a-b;}
inline W mul(W a,W b){return red(L(a)*b);}
W pw(W a,int b){W w=1;while(b){if(b%2)w=mul(w,a);b/=2;a=mul(a,a);}return w;}
W inverse(W a){
    int64_t x=0,y=1,i=mod,j=a;
    while(j){int64_t u=i/j;i-=u*j;swap(i,j);x-=u*y;swap(x,y);}
    if(i!=1)throw runtime_error("noninvertible denominator");
    W r=x<0?int64_t(mod)+x:x;assert(mul(r,a)==1);return r;
}
template<class F> inline void each(int t,const F&f){
    for(unsigned m=t;m;m&=m-1)f(countr_zero(m));
}
constexpr int N=32768,ALL=N-1;
using Part=array<int,9>;
using Sym=array<int,24>;
using Trio=array<int,3>;
struct Orb{Part p;int k;vector<int>s;};
struct Mark{int plane,v;};
using Marks=array<Mark,4>;
struct Task{Marks A;array<int,4> ord;bool hard=false;int power;};
struct TripleList{
    Trio t;
    vector<int> same;
    struct Double{uint16_t p,s;int pos;};
    struct Three{uint16_t c,d,e;};
    vector<Double> two;
    vector<Three> three;
};
struct Board{
    int nb[15]={},deg[N]={};
    bool connected[N]={};
    vector<int> sets,by[15],rec[N],mates[N];
    vector<Sym> perm;
    vector<Orb> orbs;
    vector<vector<Task>> task;
    int tid[15][15][15];
    vector<TripleList> lists;
    vector<Rep> reps;
    static Mark factor(int v,int axis){
        if(v<27){
            int x[3]={v/9,v/3%3,v%3};
            return {x[axis],3*x[(axis+1)%3]+x[(axis+2)%3]};
        }
        int a=(v-27)/9,b=(v-27)%9;
        if(a==axis)return {3,15+b};
        if(a==(axis+1)%3)return {b%3,12+b/3};
        return {b/3,9+b%3};
    }
    void symmetry(){
        array<int,3>a={0,1,2},b=a;
        do{do{for(int transpose=0;transpose<2;++transpose){
            Sym h;
            for(int i=0;i<3;++i){
                h[9+i]=(transpose?12:9)+a[i];
                h[12+i]=(transpose?9:12)+b[i];
                for(int j=0;j<3;++j){
                    int v=transpose?3*b[j]+a[i]:3*a[i]+b[j];
                    h[3*i+j]=v;h[15+3*i+j]=15+v;
                }
            }
            perm.push_back(h);
        }}while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
        assert(perm.size()==72);
        unordered_set<W> seen;Part p{};
        auto code=[&](const Sym &h){
            int tab[10]={},count=0;W m=0;
            for(int i=0;i<9;i++){
                int x=p[h[i]];if(!tab[x])tab[x]=++count;
                m=(m<<4)|tab[x];
            }
            return m;
        };
        auto gen=[&](auto&&gen,int i,int k)->void{
            if(i==9){
                if(seen.count(code(perm.front())))return;
                orbs.push_back({p,k,{}});
                for(int j=0;j<72;++j)if(seen.insert(code(perm[j])).second)orbs.back().s.push_back(j);
            }else for(int x=0;x<=k;x++){p[i]=x;gen(gen,i+1,max(k,x+1));}
        };
        gen(gen,0,0);
        assert(seen.size()==21147);
    }
    void plan(){
        // Assert that every possible cutting axis produces the supplied graph.
        Graph g("Gray");
        for(int r=0;r<3;r++){
            set<pair<int,int>> edges;
            auto label=[](Mark a){return a.plane==3?45+a.v-15:15*a.plane+a.v;};
            for(auto [u,v]:g.e){
                int a=label(factor(u,r)),b=label(factor(v,r));
                edges.emplace(min(a,b),max(a,b));
            }
            assert(edges.size()==81);
            for(int p=0;p<3;p++)for(int i=0;i<9;i++){
                assert(edges.count({15*p+i,45+i}));
                for(int x:{9+i/3,12+i%3})assert(edges.count({15*p+i,15*p+x}));
            }
        }
        reps=readreps("Gray");task.resize(72);
        for(int a=0;a<15;a++)for(int b=0;b<15;b++)for(int c=0;c<15;c++)tid[a][b][c]=-1;
        int hard=0;
        for(auto&r:reps){
            Marks marks{};Trio best{9,9,9};
            for(int i=0;i<3;i++){
                Marks next;Trio h{};
                for(int j=0;j<4;j++){
                    next[j]=factor(r.q[j],i);int k=next[j].plane;
                    if(k<3)++h[k];
                }
                sort(h.begin(),h.end(),greater<int>());
                if(h<best){best=h;marks=next;}
            }
            if(best[0]==3)hard++;
            for(int id=0;id<72;id++){
                Task t{};array<vector<int>,4> part;
                for(int i=0;i<4;i++){
                    auto [p,x]=marks[i];t.A[i]={p,perm[id][x]};part[p].push_back(i);
                }
                int fav=0;t.power=3;
                for(int p=0;p<3;p++){
                    if(!part[p].empty())--t.power;
                    if(part[p].size()>part[fav].size())fav=p;
                }
                if(best[0]==3){
                    t.hard=true;
                    sort(part[fav].begin(),part[fav].end(),[&](int a,int b){return t.A[a].v<t.A[b].v;});
                    Trio l={};int other=6;
                    for(int i=0;i<3;++i){int j=t.ord[i]=part[fav][i];l[i]=t.A[j].v;other-=j;}
                    t.ord[3]=other;
                    int &a=tid[l[0]][l[1]][l[2]];
                    if(a<0){a=lists.size();lists.push_back({l,{},{},{}});}
                }else{
                    if(best[0]<2)fav=3;
                    int a=part[fav][0];
                    int b=part[fav].size()>1?part[fav][1]:(a?0:1);
                    int n=2;t.ord[0]=a;t.ord[1]=b;
                    for(int x=0;x<4;x++)if(x!=a&&x!=b)t.ord[n++]=x;
                }
                task[id].push_back(t);
            }
        }
        assert(hard==4);
    }
    Board(){
        for(int i=0;i<9;i++)for(int j:{9+i/3,12+i%3}){
            nb[i]|=1<<j;nb[j]|=1<<i;
        }
        for(int s=1;s<N;s++){
            int x=s&-s,y=s^x;
            deg[s]=deg[y]+popcount(unsigned(nb[countr_zero(unsigned(x))]&y));
            int v=x;
            while(true){
                int u=v;each(v,[&](int i){u|=nb[i]&s;});
                if(v==u)break;
                v=u;
            }
            if(v==s){
                sets.push_back(s);connected[s]=true;
                each(s,[&](int i){by[i].push_back(s);});
            }
        }
        assert(sets.size()==2998);
        for(int s=1;s<N;s++){
            int x=s&-s,y=s^x;
            for(int a=y;;a=(a-1)&y){
                if(connected[a|x])rec[s].push_back(a|x);
                if(!a)break;
            }
        }
        // Ordered, so that the colour labels on the two marks need no swaps.
        for(int a:sets)if(a&511)for(int b:sets)if((b&511)&&!(a&b))mates[a].push_back(b);
        symmetry();plan();
        W sing=0,doub=0,trip=0,work=0;
        for(auto &r:lists){
            auto v=r.t;
            int bits=(1<<v[0])|(1<<v[1])|(1<<v[2]);
            for(int c:by[v[0]])if((c&bits)==bits)r.same.push_back(c);
            for(int i=0;i<3;i++)for(int c:by[v[i]])if((c&bits)==(1<<v[i])&&(c&511))
                for(int d:by[v[(i+1)%3]])if(!(c&d)&&((c|d)&bits)==bits)
                    r.two.push_back({uint16_t(d),uint16_t(c),i});
            for(int c:by[v[0]])if((c&bits)==(1<<v[0])&&(c&511))
                for(int d:mates[c])if((d&bits)==(1<<v[1]))
                    for(int e:mates[d])if((e&bits)==(1<<v[2])&&!(e&c)){
                        r.three.push_back({uint16_t(c),uint16_t(d),uint16_t(e)});
                        work+=popcount(unsigned(c&511))*popcount(unsigned(d&511))*popcount(unsigned(e&511));
                    }
            sing+=r.same.size();doub+=r.two.size();trip+=r.three.size();
        }
        cout<<"boundary orbits="<<orbs.size()<<" marked triples="<<lists.size()
            <<" components="<<sing<<","<<doub<<","<<trip<<" products="<<work<<" time="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
#ifdef PROFILE_BOARD
int main(){static Board B;}
#endif
#if !defined(PROFILE_BOARD) && !defined(BOARD_ONLY)
// Slots in a conditional spin tensor use the k *distinct boundary colours*.
// q is formal. The h values are fourth moments of two independent balanced
// signs on each Potts colour, averaged over injections without replacement.
struct Vec{W x[9];};
struct Mat{W x[81];W c;};
struct Moments{Vec v[3];};
struct Values{W xy[3],first[3],second[3];};
struct Triangle{W t[9][9][9];W aux[3][9];};
struct State{
    const Board &B;
    int k,k2;
    W conn[N]={},Zd[N],Z[N],cc[N],term[N],der[N];
    int nonzero[N];
    Vec w[N];
    W pow1[20]={},dpow[20]={};
    W h2,h3,h4,psi[81],H[9][9][9][9],Ksame[81][81],Kmix[81][81],fact[4];
    Vec one[24];
    Mat A[24][24],same[24][24],mix[24][24],cross[15][15];
    W single[24][24],between[15][15];
    vector<Moments> triple;
    vector<Values> values;
    W total=0,deriv=0;
    State(const Board &b):B(b),triple(b.lists.size()),values(b.reps.size()){
        h2=sub(0,inverse(sub(q,1)));
        h3=mul(2,inverse(mul(sub(q,1),sub(q,2))));
        h4=mul(sub(q,6),inverse(mul(mul(sub(q,1),sub(q,2)),sub(q,3))));
        pow1[0]=1;
        for(int i=1;i<=18;++i){
            dpow[i]=mul(i,pow1[i-1]);pow1[i]=mul(add(1,z),pow1[i-1]);
        }
        // c_C(z), connected spanning edge sets on the induced subgraph C.
        for(int s:B.sets){
            W x=pow1[B.deg[s]],y=dpow[B.deg[s]];
            for(int c:B.rec[s])if(c!=s){
                int d=B.deg[s^c];
                x=sub(x,mul(conn[c],pow1[d]));
                y=sub(y,add(mul(cc[c],pow1[d]),mul(conn[c],dpow[d])));
            }
            conn[s]=x;cc[s]=y;
        }
    }
    void kernels(int k0){
        k=k0;k2=k*k;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            psi[i*k+j]=i==j?1:h2;
            for(int l=0;l<k;l++)for(int r=0;r<k;r++){
                W h;
                if(i==j||l==r)h=(i==j&&l==r)?1:h2;
                else{
                    int d=(i==l)+(i==r)+(j==l)+(j==r);
                    h=d==2?h2:d==1?h3:h4;
                }
                H[i][j][l][r]=h;
                Ksame[i*k+j][l*k+r]=h;
                Kmix[i*k+l][j*k+r]=h;
            }
        }
    }
    void part(const Part&p){
        // If internal component C contains r_i points opposite colour i,
        // its unrestricted weight is q + sum_i ((1+z)^r_i - 1).
        for(int s:B.sets){
            int n[9]={},mask=0;
            each(s&511,[&](int a){int v=p[a];++n[v];mask|=1<<v;});
            W r=q,d=0;nonzero[s]=mask;
            each(mask,[&](int a){
                W y=sub(pow1[n[a]],1);
                r=add(r,y);d=add(d,dpow[n[a]]);w[s].x[a]=mul(conn[s],y);
            });
            term[s]=mul(conn[s],r);
            der[s]=add(mul(cc[s],r),mul(conn[s],d));
        }
        Z[0]=1;Zd[0]=0;
        for(int s=1;s<N;s++){
            W u=0,v=0;
            for(int c:B.rec[s]){
                int d=s^c;u+=mul(term[c],Z[d]);
                v+=mul(der[c],Z[d])+mul(term[c],Zd[d]);
            }
            Z[s]=red(u);Zd[s]=red(v);
        }
        fact[0]=1;
        for(int i=0;i<k;i++)fact[0]=mul(fact[0],sub(q,i));
        for(int i=1;i<=3;++i)fact[i]=mul(fact[i-1],Z[ALL]);
    }
    void tensors(const Part&p){
        fill_n(&one[0],24,Vec{});
        for(auto&r:A)fill_n(r,24,Mat{});
        for(int i=0;i<9;i++)one[15+i].x[p[i]]=1;
        for(int a:B.sets){
            W rest=Z[ALL^a],free=mul(mul(q,conn[a]),rest);
            for(unsigned b=a;b;b&=b-1){
                int u=countr_zero(b);
                each(b&(b-1),[&](int v){A[u][v].c+=free;});
            }
            each(nonzero[a],[&](int l){
                W t=mul(w[a].x[l],rest);
                for(unsigned b=a;b;b&=b-1){
                    int u=countr_zero(b);one[u].x[l]+=t;
                    each(b&(b-1),[&](int v){A[u][v].x[l*k+l]+=t;});
                }
            });
        }
        // Distinct components. All unreduced sums have <2^18 summands
        // below 2^46. Disjoint *unordered* masks number only 52449.
        for(int a:B.sets)for(int b:B.mates[a])if(a<b){
            W rest=Z[ALL^a^b];
            each(nonzero[a],[&](int l){
                W x=mul(w[a].x[l],rest);
                each(nonzero[b],[&](int h){
                    W y=mul(x,w[b].x[h]);
                    each(a,[&](int u){each(b,[&](int v){
                        if(u<v)A[u][v].x[l*k+h]+=y;
                        else A[v][u].x[h*k+l]+=y;
                    });});
                });
            });
        }
        for(int i=0;i<15;i++)for(int j=0;j<k;j++)one[i].x[j]=red(one[i].x[j]);
        for(int u=0;u<24;u++)for(int v=u+1;v<24;v++){
            Mat&t=A[u][v];t.c=red(t.c);
            if(v>=15){for(int i=0;i<k;i++)t.x[i*k+p[v-15]]=one[u].x[i];}
            else for(int j=0;j<k2;j++)t.x[j]=red(t.x[j]);
            for(int h=0;h<k;h++)for(int j=0;j<k;j++)A[v][u].x[j*k+h]=t.x[h*k+j];
            A[v][u].c=t.c;
            // Apply the fourth moment operator to the first pair.
            for(int l=0;l<k2;l++){
                L s=L(t.c)*psi[l],m=0;
                for(int j=0;j<k2;j++){
                    s+=L(t.x[j])*Ksame[l][j];
                    m+=L(t.x[j])*Kmix[l][j];
                }
                W x=red(s),y=red(m);
                same[u][v].x[l]=same[v][u].x[l]=x;
                mix[u][v].x[l]=mix[v][u].x[(l%k)*k+l/k]=y;
            }
            same[u][v].c=same[v][u].c=same[u][v].x[0];
            int power=u>=15?3:2;
            single[u][v]=single[v][u]=mul(fact[power],same[u][v].c);
        }
        for(int u=0;u<15;u++)for(int v=0;v<15;v++){
            Mat&t=cross[u][v];t.c=0;L val=0;
            for(int l=0;l<k;l++)for(int h=0;h<k;h++){
                W y=mul(one[u].x[l],one[v].x[h]);t.x[l*k+h]=y;
                val+=L(y)*psi[l*k+h];
            }
            between[u][v]=mul(fact[1],red(val));
        }
    }
    void triples(){
        for(int id=0;id<int(B.lists.size());id++){
            auto&r=B.lists[id];auto&o=triple[id];Triangle u{};
            for(int a:r.same)each(nonzero[a],[&](int i){
                u.t[i][i][i]+=mul(w[a].x[i],Z[ALL^a]);
            });
            for(auto [a,b,p]:r.two){
                W rest=Z[ALL^a^b],free=mul(q,conn[a]);
                each(nonzero[b],[&](int j){
                    W x=mul(rest,w[b].x[j]);
                    u.aux[p][j]+=mul(x,free);
                    each(nonzero[a],[&](int i){
                        u.t[p==0?j:i][p==1?j:i][p==2?j:i]+=mul(x,w[a].x[i]);
                    });
                });
            }
            for(auto [a,b,c]:r.three){
                W rest=Z[ALL^a^b^c];
                each(nonzero[a],[&](int i){
                    W x=mul(rest,w[a].x[i]);
                    each(nonzero[b],[&](int j){
                        W y=mul(x,w[b].x[j]);
                        each(nonzero[c],[&](int h){u.t[i][j][h]+=mul(y,w[c].x[h]);});
                    });
                });
            }
            // Each tensor entry counts <= 2^18 edge subsets, so <2^64.
            for(int i=0;i<k;i++)for(int j=0;j<k;j++)for(int h=0;h<k;h++)u.t[i][j][h]=red(u.t[i][j][h]);
            for(int p=0;p<3;p++)for(int l=0;l<k;l++){
                W v=0;
                for(int i=0;i<k;i++){
                    v=add(v,mul(red(u.aux[p][i]),psi[i*k+l]));
                    L b=0;
                    for(int j=0;j<k;j++)for(int h=0;h<k;h++){
                        W a=p==0?u.t[i][j][h]:p==1?u.t[j][i][h]:u.t[j][h][i];
                        b+=L(a)*H[j][h][i][l];
                    }
                    v=add(v,red(b));
                }
                o.v[p].x[l]=v;
            }
        }
    }
    inline W pairmoment(Mark a,Mark b){
        if(a.plane==b.plane||a.plane==3||b.plane==3)return single[a.v][b.v];
        return between[a.v][b.v];
    }
    void record(const Task&t,Values&R){
        auto&m=t.A;auto [a,b,c,d]=t.ord;
        int x=m[a].v,y=m[b].v,r=m[c].v,s=m[d].v;
        for(int i=0;i<3;i++){
            R.first[i]+=pairmoment(m[0],m[1+i]);
            R.second[i]+=pairmoment(m[(1+i)%3+1],m[(2+i)%3+1]);
        }
        W f=fact[t.power];
        if(t.hard){
            const auto &v=triple[B.tid[x][y][r]];
            for(int j=0;j<3;j++){
                L sum=0;for(int l=0;l<k;l++)sum+=L(v.v[j].x[l])*one[s].x[l];
                R.xy[(t.ord[j]^d)-1]+=mul(f,red(sum));
            }
        }else{
            const Mat&u=same[x][y],&v=mix[x][y],&w=mix[y][x];
            const Mat&t2=(m[c].plane==m[d].plane||r>=15||s>=15)?A[r][s]:cross[r][s];
            L E=L(u.c)*t2.c,G=0,H2=0;
            for(int i=0;i<k2;i++){
                W a=t2.x[i];E+=L(u.x[i])*a;G+=L(v.x[i])*a;H2+=L(w.x[i])*a;
            }
            R.xy[(a^b)-1]+=mul(f,red(E));
            R.xy[(a^c)-1]+=mul(f,red(G));
            R.xy[(a^d)-1]+=mul(f,red(H2));
        }
    }
    void solve(int cap,string file){
        int count=0,raw=0;auto start=clock();
        for(auto&o:B.orbs){
            if(count==cap)break;
            kernels(o.k);part(o.p);tensors(o.p);triples();
            total=add(total,mul(o.s.size(),fact[3]));
            deriv=add(deriv,mul(3*o.s.size(),mul(fact[2],Zd[ALL])));
            for(int i:o.s){
                ++raw;const auto&v=B.task[i];
                for(int j=0;j<int(v.size());++j)record(v[j],values[j]);
            }
            ++count;
            if(count%50==0||count==1||count==cap)cout<<"orbits="<<count<<" partitions="<<raw
                <<" cpu="<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
        }
        if(count!=int(B.orbs.size()))return;
        assert(raw==21147);
        W adjMoment=mul(sub(mul(mul(q,add(1,z)),mul(deriv,inverse(81))),total),inverse(sub(q,1)));
        Graph g("Gray");
        ofstream out(file);assert(out);
        out<<mod<<" "<<q<<" "<<z<<" "<<total<<" "<<deriv<<"\n";
        W eq[54][54]={};bool seen[54][54]={};int adj=0;
        for(int id=0;id<int(values.size());++id)for(int i=0;i<3;i++){
            auto &r=values[id];auto [a,b,c,d]=permq(B.reps[id].q,i);
            auto check=[&](int u,int v,W x){
                if(v<u)swap(v,u);
                if(seen[u][v])assert(eq[u][v]==x);
                seen[u][v]=true;eq[u][v]=x;
                if(g.d[u][v]==1){++adj;assert(x==adjMoment);}
            };
            W X=red(r.first[i]),Y=red(r.second[i]),XY=red(r.xy[i]);
            check(a,b,X);check(c,d,Y);
            out<<id<<" "<<i<<" "<<X<<" "<<Y<<" "<<XY<<"\n";
        }
        assert(adj>0);
        cout<<"DONE mod="<<mod<<" q="<<q<<" z="<<z<<" orbits="<<count<<" adj_tests="<<adj
            <<" cpu="<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=8){cerr<<"gray modulus_gap qnum qden tnum tden cap|-1 output\n";return 2;}
    gap=stoull(argv[1]);assert(gap>0&&gap<=511&&gap%2);mod=BASE-gap;
    q=mul(stoull(argv[2]),inverse(stoull(argv[3])));z=mul(q,mul(stoull(argv[4]),inverse(stoull(argv[5]))));
    static Board board;
    static State state(board);
    state.solve(stoi(argv[6]),argv[7]);
}
#endif
