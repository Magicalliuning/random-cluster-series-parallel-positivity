// Inspect every possible raw-negative eight-vertex skeleton from the
// independent ordered-partition table. Direct complementary subset enumeration.
#include "graph.hpp"
using E=pair<int,int>;
vector<E> edges;
struct Part{
    int p[8],k=8;
    Part(){iota(p,p+8,0);}
    int find(int i){while(p[i]!=i)i=p[i];return i;}
    void join(E e){int i=find(e.first),j=find(e.second);if(i!=j){--k;p[i]=j;}}
    bool test(E e){return find(e.first)==find(e.second);}
};
using C=array<long long,17>;
C W(const vector<E>&F,E X,E Y,Part init=Part()){
    C d{};
    auto dfs=[&](auto&&dfs,int i,Part r,Part b)->void{
        if(i==int(F.size())){
            if(r.test(X))d[r.k+b.k]+=int(r.test(Y))-int(b.test(Y));
            return;
        }
        auto a=r,h=b;a.join(F[i]);h.join(F[i]);
        dfs(dfs,i+1,a,b);dfs(dfs,i+1,r,h);
    };
    dfs(dfs,0,init,init);return d;
}
int main(){
    for(int i=1;i<8;i++)for(int j=0;j<i;j++)edges.emplace_back(j,i);
    ifstream in("results/part.neg");
    int n,g,a,b,k,q;ofstream out("results/exception.tsv");
    out<<"graph\ta\tb\tm\tK\tB\tij\tdi\tdj\tinside\tcontract5\tdelete5\tswap5\n";
    int rows=0;
    while(in>>n>>g>>a>>b>>k>>q){
        C d;for(auto&x:d)in>>x;assert(in&&n==8);
        E X=edges[a],Y=edges[b];vector<E> F;int deg[8]={};
        for(int i=0;i<28;i++)if((g>>i)&1){
            F.push_back(edges[i]);deg[edges[i].first]++;deg[edges[i].second]++;
        }
        int m=F.size();assert(W(F,X,Y)==d&&d[5]==-20);rows++;
        int K=100,B=0;vector<int> count(m);
        for(int s=1;s<256;s+=2){
            auto cross=[&](E e){return (s>>e.first^s>>e.second)&1;};
            if(!cross(X)||!cross(Y))continue;
            Part A;int h=0;for(auto e:F){if(cross(e))++h;else A.join(e);}
            if(A.k!=2||h>K)continue;
            if(h<K){K=h;B=0;fill(count.begin(),count.end(),0);}
            B++;
            for(int i=0;i<m;i++)if(!cross(F[i]))count[i]++;
        }
        int lo=10000,inner=10000,zero=0;long long total=0;
        for(int i=0;i<m;i++){
            auto [u,v]=F[i];Part S;S.join(F[i]);vector<E> H=F;H.erase(H.begin()+i);
            C r=W(H,X,Y,S),s=W(H,X,Y);
            assert(*min_element(r.begin(),r.end())>=0);
            long long sw=0;
            for(int j=0;j<m-1;j++){
                auto L=H;L.erase(L.begin()+j);
                auto w=W(L,X,Y,S);sw+=w[5];
            }
            lo=min(lo,int(r[5]));if(count[i])inner=min(inner,int(r[5]));
            zero+=!r[5];total+=sw;
            out<<g<<"\t"<<a<<"\t"<<b<<"\t"<<m<<"\t"<<K<<"\t"<<B<<"\t"<<u<<v<<"\t"<<deg[u]<<"\t"<<deg[v]<<"\t"<<count[i]<<"\t"<<r[5]<<"\t"<<s[5]<<"\t"<<sw<<"\n";
        }
        cout<<"J="<<g<<" m="<<m<<" K="<<K<<" B="<<B<<" deg=";
        for(int x:deg)cout<<x;
        cout<<" contract_min="<<lo<<" min_in="<<inner<<" zero="<<zero<<" swap="<<total<<endl;
    }
    assert(rows==10);
}
