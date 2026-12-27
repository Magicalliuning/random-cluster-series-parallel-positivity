// Low Taylor series up through d=dist(a,b)+dist(c,d), when d<2g and
// d is below the length of a 3-dimensional binary cycle code.
// Expand the Bernoulli expectation of XY*q^nullity by support Mobius
// inversion. Connected supports have 0, 1 or 2 independent cycles.
// Grow them by successively adding open ears to a marked minimal tree.
#include "graph.hpp"
#include <sstream>
#include <functional>
#include <unordered_map>
#include <ctime>
using U=uint64_t;
using E=array<U,3>;
using I=__int128_t;
using R=array<I,3>;
constexpr int MAXD=16;
I choose[390][MAXD+1];
inline void inc(I &a,I b){if(__builtin_add_overflow(a,b,&a))throw overflow_error("sum");}
inline I mul(I x,I y){I z;if(__builtin_mul_overflow(x,y,&z))throw overflow_error("product");return z;}
string dec(I x){
    if(x<0)return "-"+dec(-x);
    string s;
    do{s+=char('0'+x%10);x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
string str(const R&r){
    string s=dec(r[0]);
    if(r[1]||r[2])s+=","+dec(r[1]);
    if(r[2])s+=","+dec(r[2]);
    return s;
}
inline bool has(const E&q,int e){return (q[e/64]>>(e%64))&1;}
inline void insertEdge(E&q,int e){q[e/64]|=U(1)<<(e%64);}
struct Hash{
    size_t operator()(const E&e) const{
        U x=e[0]*0x9e3779b185ebca87ull+e[1]*0xb62222522da2dc33ull+e[2]*0x94d049bb133111ebull;
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
        return x^(x>>27);
    }
};
struct Walk{Bits V=0;E edges{};int size=0;};
struct Uni{Bits V=0;vector<int> trees;int size=0;};
struct Bi{vector<int> trees;int size=0;int64_t count=0;};
struct Audit{
    Graph g;
    int id[MX][MX]={};
    map<array<int,3>,vector<Walk>> memo;
    vector<pair<string,string>> ref;
    int cap;
    Audit(string name):g(name){
        int n=0;
        for(auto [a,b]:g.e)id[a][b]=id[b][a]=n++;
        assert(g.m<=192);
        int b=g.girth;cap=min({MAXD,2*b-1,b+(b+1)/2+(b+3)/4-1});
        ifstream in("results/"+name+".distance");
        if(in){
            ref.resize(readreps(name).size()*3);
            string line;getline(in,line);int n=0;
            while(getline(in,line)){
                int i,p,x;istringstream r(line);
                r>>i>>p;
                for(int k=0;k<4;k++)r>>x;
                auto& [d,c]=ref.at(3*i+p);assert(d.empty());
                r>>d>>c;assert(r);++n;
            }
            assert(n==int(ref.size()));
        }
    }
    const vector<Walk>&paths(int a,int b,int k){
        if(a>b)swap(a,b);
        auto[it,fresh]=memo.try_emplace({a,b,k});
        if(fresh){
            auto dfs=[&](auto&&self,int v,Walk w)->void{
                if(w.size+g.d[v][b]>k)return;
                if(v==b){
                    if(w.size==k)it->second.push_back(w);
                    return;
                }
                for(int u:g.adj[v])if(!(w.V&B(u))){
                    Walk h=w;h.V|=B(u);insertEdge(h.edges,id[v][u]);++h.size;
                    self(self,u,h);
                }
            };
            dfs(dfs,a,Walk{B(a),{},0});
        }
        return it->second;
    }
    template<class F> void ears(Bits V,const E&E0,int size,int bound,const F&emit)const{
        if(size==bound)return;
        assert(size<bound&&bound-size<g.girth);
        for(Bits x=V;x;x&=x-1){
            int start=low(x);
            auto dfs=[&](auto&&self,int v,Bits used,E H,int k)->void{
                for(int u:g.adj[v]){
                    int e=id[v][u];
                    if(has(H,e))continue;
                    E h=H;insertEdge(h,e);
                    if(V&B(u)){
                        if(u>start)emit(h,used,k+1);
                    }else if(k+1<bound&&!(used&B(u)))self(self,u,used|B(u),h,k+1);
                }
            };
            dfs(dfs,start,V,E0,size);
        }
    }
    U ntrees=0,nuni=0,nbi=0,leg=0,checked=0,counts=0,pairs=0,skipped=0;
    void one(string name,ofstream&out,Quad z,int index,int mult,int d,int L,int T,int geos){
        auto [a,b,c,f]=z;
        int d1=g.d[a][b],d2=g.d[c][f];assert(d==d1+d2);
        if(d>cap){skipped+=mult;return;}
        assert(d<2*g.girth);
        array<R,MAXD+1> coef{};
        int nt=0;int64_t dis=0;U visits=0;
        unordered_map<E,Uni,Hash> A;
        unordered_map<E,Bi,Hash> H;
        for(int i=d1;i<=d;i+=2){
            auto& X=paths(a,b,i);
            for(int j=d2;j<=d;j+=2){
                auto& Y=paths(c,f,j);
                for(auto&x:X)for(auto&y:Y){
                    ++visits;
                    int n=pop(x.V&y.V);
                    if(!n){if(i+j==d)++dis;continue;}
                    int s=i+j+1-n;
                    if(s>d)continue;
                    int edges=0;
                    for(int h=0;h<3;h++)edges+=popcount(x.edges[h]&y.edges[h]);
                    if(edges!=n-1)continue;
                    Bits V=x.V|y.V;
                    assert(pop(V)==s+1&&s==i+j-edges&&s*2>d);
                    E u;
                    for(int h=0;h<3;h++)u[h]=x.edges[h]|y.edges[h];
                    inc(coef[s][0],1);++nt;
                    ears(V,u,s,d,[&](E w,Bits t,int k){
                        Uni&r=A[w];
                        if(!r.size){r.size=k;r.V=t;}
                        assert(r.V==t&&r.size==k&&pop(t)==k);
                        assert(r.trees.empty()||r.trees.back()<nt);
                        r.trees.push_back(nt);
                    });
                }
            }
        }
        inc(coef[d][0],I(dis)-I(g.s[a][b])*g.s[c][f]);
        for(auto&[w,r]:A){
            inc(coef[r.size][0],-I(r.trees.size()));inc(coef[r.size][1],1);
            ears(r.V,w,r.size,d,[&](E h,Bits u,int k){
                Bi&s=H[h];if(!s.size)s.size=k;
                assert(k==s.size&&pop(u)==k-1);
                ++s.count;s.trees.insert(s.trees.end(),r.trees.begin(),r.trees.end());
            });
        }
        for(auto&[w,r]:H){
            I copies=r.trees.size();
            sort(r.trees.begin(),r.trees.end());
            I dist=unique(r.trees.begin(),r.trees.end())-r.trees.begin();
            inc(coef[r.size][0],copies-dist);inc(coef[r.size][1],-I(r.count));inc(coef[r.size][2],1);
        }
        R td{},dd{};
        for(int j=1;j<=d;j++){
            auto x=coef[j];
            if(j<L)assert(x==R{});
            if(j==L)assert((x==R{T,0,0}));
            if(j<g.girth)assert(!x[1]&&!x[2]);
            for(int k=0;k<3;k++){
                inc(td[k],mul(x[k],choose[d-1][j-1])*(((d-j)&1)?-1:1));
                inc(dd[k],mul(x[k],choose[2*g.m-j][d-j]));
            }
        }
        for(I u:dd)assert(u>=0);
        if(!ref.empty()){
            auto [v,t]=ref[index];
            if(t!=str(td)||v!=str(dd)){
                cerr<<"MISMATCH "<<name<<" "<<index<<" expected="<<v<<" "<<t<<" got="<<str(dd)<<" "<<str(td)<<endl;
                throw runtime_error("low series");
            }
            checked+=mult;
        }
        out<<index/3<<" "<<index%3<<" "<<mult<<" "<<d<<" "<<L<<" "<<geos<<" "<<str(dd)<<" "<<str(td)
            <<" "<<nt<<" "<<A.size()<<" "<<H.size()<<" "<<dis;
        for(int j=1;j<=d;j++)out<<" "<<str(coef[j]);
        out<<"\n";
        ntrees+=nt;nuni+=A.size();nbi+=H.size();leg+=dis;counts+=mult;pairs+=visits;
    }
    void run(string name){
        auto reps=readreps(name);
        ifstream f("results/"+name+".low");
        ofstream out("results/"+name+".ears");
        out<<"id p mult d L geo det_d cov_d trees unicyclic bicyclic disjoint p1...pd\n";
        for(int i=0;i<int(reps.size());i++){
            for(int j=0;j<3;j++){
                Quad q;int m,d,l,t,s,v,h;
                f>>q[0]>>q[1]>>q[2]>>q[3]>>m>>d>>l>>t>>s>>v>>h;
                assert(f&&m==reps[i].mult&&q==permq(reps[i].q,j));
                one(name,out,q,3*i+j,m,d,l,t,s);
            }
            if(i%500==499)cout<<"progress "<<name<<" "<<i+1<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        assert(out);
        cout<<"EARS "<<name<<" cap="<<cap<<" paired="<<counts<<" skipped="<<skipped<<" exact_overlap="<<checked
            <<" tree="<<ntrees<<" uni="<<nuni<<" bi="<<nbi<<" disjoint="<<leg<<" visits="<<pairs<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    for(int i=0;i<390;i++){
        choose[i][0]=1;
        for(int j=1;j<=min(i,MAXD);j++)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    for(int i=1;i<argc;i++){
        string name=argv[i];Audit g(name);g.run(name);
    }
}
