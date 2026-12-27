// Exact small-minor basis test, unrelated to any series-parallel induction.
// Generate ALL simple graph isomorphism classes up to 7 vertices, including
// disconnected graphs; test every pair of unordered vertex pairs.
#include <algorithm>
#include <array>
#include <iostream>
#include <iomanip>
#include <cstdint>
#include <vector>
#include <set>
#include <bit>
#include <cassert>
#include <fstream>
#include <string>
using namespace std;
using M=uint32_t;
int edge(int a,int b){if(a>b)swap(a,b);return b*(b-1)/2+a;}
M bit(int x){return M(1)<<x;}
struct Graph{
    int n;M mask;
    int deg[8]={};
    int u[29],v[29],m=0;
    M adj[8]={};
    Graph(int n,M g):n(n),mask(g){
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(g&bit(edge(j,i))){
            ++deg[i];++deg[j];adj[i]|=bit(j);adj[j]|=bit(i);
            u[m]=j;v[m++]=i;
        }
    }
    M canon(){
        array<int,8> sig{};
        for(int i=0;i<n;i++){
            sig[i]=deg[i]<<24;
            for(M x=adj[i];x;x&=x-1)sig[i]+=1<<(3*deg[countr_zero(x)]);
        }
        array<int,8> order=sig;assert(1<=n&&n<=7);
        for(int i=1;i<n;++i)for(int j=i;j>0&&order[j]<order[j-1];--j)swap(order[j],order[j-1]);
        M candidate[8]={};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(sig[j]==order[i])candidate[i]|=bit(j);
        M best=~M(0);int p[8]={};
        auto go=[&](auto&&self,int i,M free,M g)->void{
            if(g>=best)return;
            if(i==n){best=g;return;}
            for(M t=free&candidate[i];t;t&=t-1){
                int x=countr_zero(t);M h=g;
                for(int j=0;j<i;++j)if(adj[x]&bit(p[j]))h|=bit(edge(j,i));
                p[i]=x;self(self,i+1,free^bit(x),h);
            }
        };
        go(go,0,bit(n)-1,0);return best;
    }
};
struct Totals{
    long long graphs=0,assignments=0,pairpairs=0,rawbad=0,prefixbad=0,bernbad=0,nonzero=0;
};
struct Part{M labels,conn;int k;};
void check(Graph&G,Totals&T,ofstream&out){
    int n=G.n,m=G.m;
    int pairs=n*(n-1)/2;
    assert(n<=7&&m<=21);
    int d[15][21][21]={};
    M N=bit(m),root=0;
    for(int j=0;j<n;++j)root|=M(j)<<(3*j);
    vector<Part> all(N);
    all[0]={root,0,n};
    for(M x=1;x<N;++x){
        int i=countr_zero(x);
        auto [l,c,k]=all[x&(x-1)];
        M a=(l>>(3*G.u[i]))&7,b=(l>>(3*G.v[i]))&7;
        if(a!=b){
            M as=0,bs=0;
            for(int z=0;z<n;z++){
                M r=(l>>(3*z))&7;
                if(r==b){bs|=bit(z);l^=(a^b)<<(3*z);}
                if(r==a)as|=bit(z);
            }
            for(M h=as;h;h&=h-1)for(M j=bs;j;j&=j-1)c|=bit(edge(countr_zero(h),countr_zero(j)));
            --k;
        }
        all[x]={l,c,k};
    }
    // Each unordered complementary edge split enters once. Its contribution
    // is the outer product of the difference of the two connectivity vectors.
    for(M x=0;x<N/2;++x){
        auto r=all[x],s=all[N-1-x];
        int k=r.k+s.k;M diff=r.conn^s.conn;
        for(M i=diff;i;i&=i-1){
            int a=countr_zero(i);
            for(M j=i;j;j&=j-1){
                int b=countr_zero(j);
                d[k][a][b]+=(((r.conn>>a)^(r.conn>>b))&1)?-1:1;
            }
        }
    }
    ++T.graphs;T.assignments+=N;
    for(int a=0;a<pairs;++a)for(int b=a;b<pairs;++b){
        ++T.pairpairs;
        int s=0,nn=0;bool neg=false,pre=false,bern=false;
        int64_t c[15]={};
        for(int k=0;k<=2*n;++k){
            int y=d[k][a][b];nn+=y!=0;neg|=y<0;s+=y;pre|=s<0;c[k]=y;
        }
        if(nn)++T.nonzero;
        if(pre){
            for(int end=1;end<=2*n;++end)for(int j=end;j>0;--j)c[j]+=c[j-1];
            for(int k=0;k<=2*n;++k)bern|=c[k]<0;
        }
        T.rawbad+=neg;T.prefixbad+=pre;T.bernbad+=bern;
        if(neg){
            out<<n<<" "<<G.mask<<" "<<a<<" "<<b;
            for(int k=0;k<=2*n;++k){out<<" "<<d[k][a][b];}out<<"\n";
        }
    }
}
int main(){
    set<M> graphs{0};int counts[]={1,1,2,4,11,34,156,1044};
    ofstream bad("results/minors.neg"),list("results/minors.list");
    for(int n=1;n<=7;++n){
        set<M> next;
        for(M g:graphs)for(M m=0;m<bit(n-1);++m){
            Graph G(n,g|(m<<((n-1)*(n-2)/2)));
            next.insert(G.canon());
        }
        graphs.swap(next);
        assert(int(graphs.size())==counts[n]);
        Totals tally;
        for(M g:graphs){
            Graph G(n,g);list<<n<<" "<<g<<"\n";
            check(G,tally,bad);
        }
        cout<<"n="<<n<<" classes="<<tally.graphs<<" assignments="<<tally.assignments<<" pairs_with_repetition="<<tally.pairpairs
            <<" nonzero="<<tally.nonzero<<" rawbad="<<tally.rawbad<<" prefixbad="<<tally.prefixbad
            <<" bernbad="<<tally.bernbad<<endl;
    }
}
