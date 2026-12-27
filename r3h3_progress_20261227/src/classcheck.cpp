// Independent audit of the unlabeled simple graph list, via action sizes.
// Distinctness plus edge-stratified labelled masses gives an exact cover.
#include <algorithm>
#include <bit>
#include <cassert>
#include <array>
#include <set>
#include <map>
#include <vector>
#include <iostream>
#include <fstream>
#include <ctime>
#include <cstdint>
#include <numeric>
#include <string>
using namespace std;
using U=uint64_t;
int ed(int a,int b){if(a>b)swap(a,b);return b*(b-1)/2+a;}
pair<U,int> audit(int n,U g){
    unsigned N[9]={};int deg[9]={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g>>ed(i,j)&1){
        N[i]|=1u<<j;N[j]|=1u<<i;++deg[i];++deg[j];
    }
    // Signatures use common-neighbour counts and are invariant under
    // graph isomorphism. Enumerate ALL permutations of equal signatures.
    U sig[9]={};int p[9],idx[16];
    for(int i=0;i<n;i++){
        sig[i]=U(deg[i])<<50;
        for(int j=0;j<n;j++)if(N[i]>>j&1){
            sig[i]+=U(1)<<(4*popcount(N[i]&N[j]));
            sig[i]+=U(deg[j])<<36;
        }
        idx[i]=i;
    }
    sort(idx,idx+n,[&](int i,int j){return sig[i]<sig[j];});
    U key=0;int aut=0;int tab[9]={};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(sig[j]==sig[idx[i]])tab[i]|=1<<j;
    auto dfs=[&](auto&&dfs,int i,unsigned marked,U code)->void{
        if(i==n){
            if(code>key){key=code;aut=0;}
            if(code==key)++aut;
            return;
        }
        for(unsigned v=tab[i]&~marked;v;v&=v-1){
            int x=countr_zero(v);p[i]=x;U c=0;
            for(int j=0;j<i;j++)c|=U(N[x]>>p[j]&1)<<j;
            dfs(dfs,i+1,marked|(1u<<x),code|(c<<(i*(i-1)/2)));
        }
    };
    dfs(dfs,0,0,0);assert(aut>0);return {key,aut};
}
void classes(){
    ifstream in("results/sym9.list");
    map<int,vector<U>> all;int n;U g;
    while(in>>n>>g){assert(1<=n&&n<=9);all[n].push_back(g);}
    assert(all.size()==9);
    ofstream out("results/classes.tsv");
    out<<"n\tclasses\tlabelled\tn_colours\tn_tested\n";
    int fac=1;
    for(auto &[n,G]:all){
        fac*=n;int M=n*(n-1)/2;
        set<U> seen;U mass[37]={};U assignments=0;
        for(U g:G){
            assert(g<(U(1)<<M));auto [a,z]=audit(n,g);
            assert(seen.insert(a).second&&fac%z==0);
            mass[popcount(g)]+=fac/z;
            assignments+=U(1)<<popcount(g);
        }
        U z=1,sum=0;
        for(int j=0;j<=M;++j){assert(mass[j]==z);sum+=z;z=z*(M-j)/(j+1);}
        assert(sum==(U(1)<<M));
        out<<n<<"\t"<<seen.size()<<"\t"<<sum<<"\t"<<assignments<<"\t"<<G.size()*M*(M+1)/2<<"\n";
        cout<<"COVER n="<<n<<" representatives="<<seen.size()<<" labelled="<<sum<<" assignments="<<assignments
            <<" events="<<G.size()*M*(M+1)/2<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
struct DS{
    uint8_t p[9];int k;
    DS(int n):k(n){iota(p,p+9,0);}
    int rep(int x)const{while(p[x]!=x)x=p[x];return x;}
    void merge(int a,int b){a=rep(a);b=rep(b);if(a!=b)p[a]=b,--k;}
    bool linked(pair<int,int>q)const{return rep(q.first)==rep(q.second);}
};
struct Row{int a,b,pre,bern;int64_t d[19]={},f[19]={};};
void negative(){
    ifstream in("results/sym9.neg");int n;U g;
    map<pair<int,U>,vector<Row>> groups;
    while(in>>n>>g){
        Row r;in>>r.a>>r.b>>r.pre>>r.bern;
        for(int k=0;k<=2*n;k++)in>>r.d[k];
        assert(in&&1<=n&&n<=9);groups[{n,g}].push_back(r);
    }
    U assignments[10]={},rows[10]={},graphs[10]={},prefixbad[10]={},otherbad[10]={};int minm[10];fill_n(minm,10,99);
    ofstream out("results/negative_audit.tsv");
    out<<"n\tgraph\tx\ty\tedges\tprefix_ok\tshift_q1_ok\tbernstein_ok\n";
    for(auto&[ng,group]:groups){
        auto [n,g]=ng;vector<pair<int,int>> E,pairs;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            pairs.push_back({i,j});
            if(g>>ed(i,j)&1)E.push_back({i,j});
        }
        auto dfs=[&](auto&&dfs,int pos,DS A,DS B)->void{
            if(pos==int(E.size())){
                ++assignments[n];
                for(auto&r:group)if(A.linked(pairs[r.a]))
                    r.f[A.k+B.k]+=int(A.linked(pairs[r.b]))-int(B.linked(pairs[r.b]));
                return;
            }
            DS a=A,b=B;
            auto [u,v]=E[pos];a.merge(u,v);b.merge(u,v);
            dfs(dfs,pos+1,a,B);dfs(dfs,pos+1,A,b);
        };
        dfs(dfs,0,DS(n),DS(n));
        ++graphs[n];minm[n]=min(minm[n],int(E.size()));
        for(auto&r:group){
            ++rows[n];int64_t cum=0,shift[19]={},bern[19]={};bool pre=true,isneg=false;
            for(int i=0;i<=2*n;i++){
                assert(r.f[i]==r.d[i]);isneg|=r.d[i]<0;
                cum+=r.d[i];pre&=cum>=0;
                int64_t choose=1;
                for(int j=0;j<=i;j++){shift[j]+=r.d[i]*choose;choose=choose*(i-j)/(j+1);}
                choose=1;
                for(int j=0;j<=2*n-i;j++){bern[i+j]+=r.d[i]*choose;choose=choose*(2*n-i-j)/(j+1);}
            }
            bool right=*min_element(shift,shift+2*n+1)>=0;
            bool left=*min_element(bern,bern+2*n+1)>=0;
            assert(isneg&&int(!pre)==r.pre&&int(!left)==r.bern);
            prefixbad[n]+=!pre;otherbad[n]+=!right||!left;
            out<<n<<"\t"<<g<<"\t"<<r.a<<"\t"<<r.b<<"\t"<<E.size()<<"\t"<<pre<<"\t"<<right<<"\t"<<left<<"\n";
        }
    }
    for(int n=1;n<=9;n++)if(rows[n])
        cout<<"NEGATIVE_REPLAY n="<<n<<" graphs="<<graphs[n]<<" events="<<rows[n]<<" assignments="<<assignments[n]<<" min_edges="<<minm[n]
            <<" prefixbad="<<prefixbad[n]<<" uncertified="<<otherbad[n]<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    if(string(argv[1])=="classes")classes();
    else if(string(argv[1])=="negative")negative();
    else return 2;
}
