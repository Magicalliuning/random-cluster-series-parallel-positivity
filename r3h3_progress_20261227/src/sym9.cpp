// Extension to 9 vertices using the symmetry between complementary colours.
// Histograms store the combined mass of the two orderings of a pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <unordered_map>
#include <ctime>
#include <cstdlib>
#include <memory>
using namespace std;
using U=uint64_t;
int edge(int a,int b){if(a>b)swap(a,b);return b*(b-1)/2+a;}
U one(int a){return 1ULL<<a;}
int N,M;
U canonical(U edges){
    int degree[9]={};
    int adj[9]={};
    for(int j=1;j<N;j++)for(int i=0;i<j;i++)if(edges&one(edge(i,j))){
        ++degree[i];++degree[j];adj[i]|=1<<j;adj[j]|=1<<i;
    }
    // The only logical requirement is that the chosen label is a permutation
    // of the input. Restrict the search by an invariant order of signatures.
    U sig[9]={},wanted[9]={};
    for(int i=0;i<N;++i){
        sig[i]=U(degree[i])<<40;
        for(int t=adj[i];t;t&=t-1)sig[i]+=one(4*degree[countr_zero(unsigned(t))]);
        wanted[i]=sig[i];
        for(int k=i;k>0&&wanted[k]>wanted[k-1];--k)swap(wanted[k],wanted[k-1]);
    }
    int cand[9]={},a[9]={};
    for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(sig[j]==wanted[i])cand[i]|=1<<j;
    U best=~U(0);
    auto visit=[&](auto&&visit,int k,int free,U code)->void{
        if(code>=best)return;
        if(k==N){best=code;return;}
        for(int m=free&cand[k];m;m&=m-1){
            int v=countr_zero(unsigned(m));a[k]=v;
            U next=code;
            for(int l=0;l<k;++l)if(adj[v]>>a[l]&1)next|=one(edge(l,k));
            visit(visit,k+1,free^(1<<v),next);
        }
    };
    visit(visit,0,(1<<N)-1,0);
    return best;
}
struct Part{U con;int k;array<int,36>join;};
vector<Part> P;
int blank,B;
void buildpart(){
    P.clear();
    int x[9]={};
    vector<array<int,9>> cliques;
    unordered_map<U,int> idx;
    auto gen=[&](auto&&gen,int i,int k)->void{
        if(i<N){
            for(int j=0;j<=k;++j){x[i]=j;gen(gen,i+1,max(j+1,k));}
            return;
        }
        U t=0;array<int,9> groups{};
        for(int a=0;a<N;++a)for(int b=0;b<N;++b)if(x[a]==x[b]){
            groups[a]|=1<<b;if(a<b)t|=one(edge(a,b));
        }
        if(!t)blank=P.size();
        idx[t]=P.size();P.push_back({t,k,{}});cliques.push_back(groups);
    };
    gen(gen,0,0);B=P.size();assert(int(idx.size())==B);
    for(int i=0;i<B;++i)for(int u=1;u<N;++u)for(int v=0;v<u;++v){
        U t=P[i].con;
        if(cliques[i][u]!=cliques[i][v]){
            for(unsigned a=cliques[i][u];a;a&=a-1)for(unsigned b=cliques[i][v];b;b&=b-1)
                t|=one(edge(countr_zero(a),countr_zero(b)));
        }
        P[i].join[edge(u,v)]=idx.at(t);
    }
}
struct Node{map<int,int> child;bool test=false;};
vector<Node> trie;
void insert(U t){
    int v=0;
    for(U r=t;r;r&=r-1){
        int a=countr_zero(r);
        auto [it,newnode]=trie[v].child.emplace(a,int(trie.size()));
        v=it->second;
        if(newnode)trie.emplace_back();
    }
    trie[v].test=true;
}
struct Item{uint16_t a,b;uint32_t offset;U cnt;};
U *temp;
uint32_t base[21147];
struct Totals{U tested=0,assignments=0,pairs=0,nz=0,neg=0,prebad=0,bernbad=0,states=0,peak=0;};
Totals T;
ofstream out,negative;
void score(U g,const vector<Item>& L){
    int64_t D[19][36][36]={};
    U sum=0;
    for(auto [ra,rb,off,c]:L){
        auto &A=P[ra],&C=P[rb];sum+=c;
        if(ra==rb)continue;
        assert(!(c&1));
        int64_t weight=c>>1;
        int k=A.k+C.k;
        U plus=A.con&~C.con,minus=C.con&~A.con;
        for(U m=plus|minus;m;m&=m-1){
            int i=countr_zero(m);int64_t *row=D[k][i];
            int64_t w=((A.con>>i)&1)?weight:-weight;
            for(U z=m&plus;z;z&=z-1)row[countr_zero(z)]+=w;
            for(U z=m&minus;z;z&=z-1)row[countr_zero(z)]-=w;
        }
    }
    assert(sum==one(popcount(g)));
    ++T.tested;T.assignments+=sum;
    for(int a=0;a<M;++a)for(int b=a;b<M;++b){
        ++T.pairs;
        int64_t r[19]={},prefix=0;bool nz=false,neg=false,bad=false,bern=false;
        for(int k=0;k<=2*N;++k){
            int64_t y=D[k][a][b];r[k]=y;nz|=y!=0;neg|=y<0;prefix+=y;bad|=prefix<0;
        }
        if(bad){
            // coefficients of (1+x)^(2N) D(x/(1+x))
            for(int d=1;d<=2*N;++d)for(int i=d;i>0;--i)r[i]+=r[i-1];
            for(int k=0;k<=2*N;++k)bern|=r[k]<0;
        }
        T.nz+=nz;T.neg+=neg;T.prebad+=bad;T.bernbad+=bern;
        if(neg){
            negative<<N<<" "<<g<<" "<<a<<" "<<b<<" "<<bad<<" "<<bern;
            for(int k=0;k<=2*N;++k)negative<<" "<<D[k][a][b];
            negative<<"\n";
        }
    }
    if(T.tested%2000==0){
        negative.flush();
        cout<<"monitor n="<<N<<" classes="<<T.tested<<" states="<<T.states<<" negative="<<T.neg<<" prefixbad="<<T.prebad<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
void visit(int v,U g,const vector<Item>&L){
    T.states+=L.size();T.peak=max(T.peak,U(L.size()));
    if(trie[v].test)score(g,L);
    for(auto [e,w]:trie[v].child){
        vector<Item> dst;dst.reserve(L.size()*2);
        auto add=[&](int a,int b,U n){
            if(a>b)swap(a,b);
            uint32_t k=base[a]+b;
            if(!temp[k])dst.push_back({uint16_t(a),uint16_t(b),k,0});
            temp[k]+=n;
        };
        for(auto [a,b,off,c]:L){
            add(P[a].join[e],b,c);
            add(a,P[b].join[e],c);
        }
        for(auto& k:dst){k.cnt=temp[k.offset];temp[k.offset]=0;}
        visit(w,g|one(e),dst);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    const int mx=stoi(argv[1]);if(mx<1||mx>9)return 2;
    set<U> graphs{0};
    out.open("results/sym9.list");negative.open("results/sym9.neg");
    ifstream previous("results/part.list");
    for(N=1;N<=mx;++N){
        M=N*(N-1)/2;set<U> nxt;
        for(U parent:graphs)for(U adj=0;adj<one(N-1);adj++)
            nxt.insert(canonical(parent|(adj<<(M-N+1))));
        graphs.swap(nxt);
        if(N<=8){
            set<U> other;
            for(size_t i=0;i<graphs.size();++i){
                int n;U h;previous>>n>>h;assert(previous&&n==N);other.insert(canonical(h));
            }
            assert(other==graphs);
        }
        buildpart();trie.clear();trie.emplace_back();
        for(U g:graphs){insert(g);out<<N<<" "<<g<<"\n";}
        out.flush();
        assert(B<=21147);
        temp=(U*)calloc(size_t(B)*(B+1)/2,sizeof(U));
        if(!temp)return 3;
        for(int i=0;i<B;++i)base[i]=i*B-i*(i+1)/2;
        T=Totals{};
        cout<<"start n="<<N<<" count="<<graphs.size()<<" trie="<<trie.size()<<" Bell="<<B<<endl;
        visit(0,0,{{uint16_t(blank),uint16_t(blank),0,1}});
        free(temp);
        assert(T.tested==graphs.size());
        cout<<"DONE n="<<N<<" classes="<<T.tested<<" assignments="<<T.assignments<<" pairs="<<T.pairs<<" nz="<<T.nz
            <<" neg="<<T.neg<<" prebad="<<T.prebad<<" bernbad="<<T.bernbad<<" states="<<T.states<<" peak="<<T.peak
            <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        negative.flush();
    }
}
