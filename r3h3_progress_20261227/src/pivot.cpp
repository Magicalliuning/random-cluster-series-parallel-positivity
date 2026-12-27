// Lower bounds for two simultaneous pivotal events in product percolation.
// Condition on the entire open component of one end of a chosen oriented
// edge after deleting the edge. Source components for a fixed pivot are
// disjoint. Scores at different pivots are NEVER added together.
#include "graph.hpp"
#include <ctime>
#include <sstream>
#include <limits>
#include <cstring>
using U=__uint128_t;
constexpr int DEG=28, MAX_SHORE=11, CUT=MAX_SHORE+2, NT=19, INF=32;
const int tn[NT]={1,1,1,1,2,4,9,1,11,5,3,7,2,5,3,4,5,8,10};
const int td[NT]={10,5,3,2,3,5,10,1,10,4,2,4,1,2,1,1,1,1,1};
U wt[DEG+1][CUT+1][NT],den[NT];
string print128(U a){string s;do{s+=char('0'+a%10);a/=10;}while(a);reverse(s.begin(),s.end());return s;}
U power(unsigned a,int k){U x=1;for(int i=0;i<k;i++){assert(x<=~U(0)/a);x*=a;}return x;}
void init(){
    for(int k=0;k<NT;k++){
        int a=tn[k],b=td[k];den[k]=power(a+b,DEG);
        for(int i=0;i<=DEG;i++)for(int j=0;j<=CUT&&j+i<=DEG;j++)
            wt[i][j][k]=power(a,i)*power(b,j)*power(a+b,DEG-i-j);
    }
}
struct Request{int id,pivot;};
struct Query{
    int z;uint8_t d;uint8_t b;
};
struct Counts{
    uint32_t c[DEG+1][CUT+1]{};
    array<U,NT> score()const{
        array<U,NT> r{};
        for(int i=1;i<=DEG;i++)for(int j=1;j<=CUT&&j+i<=DEG;j++){
            unsigned a=c[i][j];if(!a)continue;
            for(int k=0;k<NT;k++){
                U v=wt[i][j][k];assert(v<=den[k]/a && r[k]<=den[k]-v*a);
                r[k]+=v*a;
            }
        }
        return r;
    }
};
struct Best{
    array<U,NT> num{};array<int,NT> piv{};
    void improve(const array<U,NT>&p,int e){for(int j=0;j<NT;j++)if(p[j]>num[j])num[j]=p[j],piv[j]=e;}
};
struct Pivot{
    const Graph&g;int u,v,limit;
    vector<Query> from[MX];
    vector<Counts> counts;
    alignas(64) uint8_t d[MX][128],steiner[MX][128];
    uint64_t sets=0,hits=0;
    Pivot(const Graph&g,int u,int v,int l):g(g),u(u),v(v),limit(l){}
    void calc(Bits in){
        int n=g.n;
        memset(d,INF,sizeof(d));memset(steiner,INF,sizeof(steiner));
        Bits left=g.all^in;
        for(Bits W=left;W;W&=W-1){
            int i=low(W),q[MX],len=1;q[0]=i;d[i][i]=0;
            for(int a=0;a<len;++a){
                int x=q[a],z=d[i][x]+1;
                for(int y:g.adj[x])if(!(B(y)&in)&&d[i][y]==INF&&z<INF){
                    q[len++]=y;d[i][y]=z;
                }
            }
        }
        // Values below INF are exact min_w d(v,w)+d(w,b)+d(w,d).
        // No distances ever wrap: each summand lies in [0,32].
        for(Bits W=left;W;W&=W-1){
            int w=low(W);
            for(int b=0;b<n;b++){
                int e=d[v][w]+d[w][b];if(e>=INF)continue;
                for(int j=0;j<n;j++)
                    steiner[b][j]=min(steiner[b][j],uint8_t(e+d[w][j]));
            }
        }
    }
    void visit(Bits in,int h,int cut){
        ++sets;
        if(h<2||h+cut>DEG)return;
        bool done=false;
        for(Bits x=in&~B(u);x;x&=x-1){
            int c=low(x);
            for(auto Q:from[c]){
                if((B(Q.b)|B(Q.d))&in)continue;
                if(!done)calc(in),done=true;
                int a=h+steiner[Q.b][Q.d];
                if(a+cut>DEG)continue;
                uint32_t&k=counts[Q.z].c[a][cut];
                assert(k<UINT32_MAX);++k;++hits;
            }
        }
    }
    // Each connected set containing u but not v exactly once: a frontier
    // choice permanently excludes every candidate skipped before it.
    void dfs(Bits in,Bits front,Bits forbidden,int h,int cut){
        assert(!(in&forbidden)&&!(in&front)&&!(front&forbidden));
        assert(cut>=1&&cut<=h+2&&h==pop(in));
        visit(in,h,cut);
        if(h==limit)return;
        while(front){
            int x=low(front);front^=B(x);
            dfs(in|B(x),front|(g.nb[x]&~(in|forbidden)),forbidden,h+1,cut+3-2*pop(g.nb[x]&in));
            forbidden|=B(x);
        }
    }
};
void run(string name,int limit){
    Graph g(name);auto reps=readreps(name);
    using Perm=array<int,MX>;
    using Key=array<int,3>;
    using Arc=pair<int,int>;
    map<Arc,map<Key,vector<Request>>> tasks;
    vector<Perm> aut;ifstream a("data/"+name+".aut");assert(a);
    while(true){
        Perm p{};if(!(a>>p[0]))break;
        for(int i=1;i<g.n;i++)a>>p[i];
        assert(a);Bits chk=0;
        for(int i=0;i<g.n;i++){assert(0<=p[i]&&p[i]<g.n);chk|=B(p[i]);}
        assert(chk==g.all);
        for(auto[x,y]:g.e)assert(B(p[x])&g.nb[p[y]]);
        aut.push_back(p);
    }
    assert(!aut.empty());
    map<Arc,Perm> ren;
    for(int u=0;u<g.n;u++)for(int v:g.adj[u]){
        int bp=-1,score=MX*MX;
        for(int k=0;k<int(aut.size());k++){
            int s=aut[k][u]*MX+aut[k][v];if(s<score)score=s,bp=k;
        }
        ren[{u,v}]=aut[bp];
    }
    vector<Best> best(3*reps.size());
    for(int i=0;i<int(best.size());++i){
        auto z=permq(reps[i/3].q,i%3);
        for(int a=0;a<4;a++){
            int u=z[a];
            for(int v:g.adj[u]){
                auto&f=ren.at({u,v});
                int b=f[z[a^1]],c=f[z[a^2]],d=f[z[a^3]];if(c>d)swap(c,d);
                tasks[{f[u],f[v]}][{b,c,d}].push_back({i,u*g.n+v});
            }
        }
    }
    long long queries=0,shores=0,used=0;
    for(auto&[e,m]:tasks){
        Pivot Z(g,e.first,e.second,limit);Z.counts.resize(m.size());
        int j=0;
        for(auto&[key,rr]:m){
            auto[b,c,d]=key;
            Z.from[c].push_back({j,uint8_t(d),uint8_t(b)});
            Z.from[d].push_back({j,uint8_t(c),uint8_t(b)});++j;
        }
        Z.dfs(B(Z.u),g.nb[Z.u]&~B(Z.v),B(Z.v),1,3);
        queries+=j;shores+=Z.sets;used+=Z.hits;
        cout<<"ARC "<<name<<" "<<Z.u<<" "<<Z.v<<" req="<<j<<" shores="<<Z.sets<<" usable="<<Z.hits
            <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        j=0;
        for(auto&[key,rr]:m){
            auto s=Z.counts[j++].score();
            for(auto r:rr)best[r.id].improve(s,r.pivot);
        }
    }
    ofstream f("results/"+name+".pivots");assert(f);
    f<<limit<<" "<<DEG<<" "<<NT<<" "<<best.size()<<"\n";
    for(int j=0;j<NT;j++)f<<tn[j]<<" "<<td[j]<<" "<<print128(den[j])<<"\n";
    U least[NT];fill_n(least,NT,~U(0));long long fail[NT]={},total=0;
    for(int i=0;i<int(best.size());i++){
        auto&b=best[i];
        f<<i/3<<" "<<i%3<<" "<<reps[i/3].mult;
        total+=reps[i/3].mult;
        for(int j=0;j<NT;j++){
            assert(b.num[j]<=den[j]/4);least[j]=min(least[j],b.num[j]);
            if(!b.num[j])fail[j]+=reps[i/3].mult;
            f<<" "<<b.piv[j]<<" "<<print128(b.num[j]);
        }
        f<<"\n";
    }
    for(int j=0;j<NT;j++){
        cout<<"MIN "<<name<<" t="<<tn[j]<<"/"<<td[j]<<" missing="<<fail[j]
            <<" exact="<<print128(least[j])<<"/"<<print128(den[j])<<endl;
    }
    cout<<"PIVOT "<<name<<" arcs="<<tasks.size()<<" queries="<<queries<<" rooted_sets="<<shores
        <<" terms="<<used<<" pairs="<<total<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
    assert(argc>=3);int limit=stoi(argv[1]);assert(1<=limit&&limit<=MAX_SHORE);
    init();
    for(int i=2;i<argc;i++)run(argv[i],limit);
}
