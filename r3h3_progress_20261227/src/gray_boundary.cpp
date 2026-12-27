// Independent exact Gray polynomial on four parallel line vertices.
// No spin moments, modular evaluation or connectivity-DAG code is used.
#include "graph.hpp"
#include <unordered_map>
#include <ctime>
using U=uint64_t;
using I=__uint128_t;
string dec(I x){
    string s;do{s.push_back('0'+x%10);x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
int ix(int a,int b){if(a>b)swap(a,b);return b*(b-1)/2+a;}
U pairmask(int a,int b){return U(1)<<ix(a,b);}
using Labels=array<int,9>;
struct Class{
    Labels lab;U key;
    int levels;
    vector<U> copies;
    // T[q^l z^k] for one particular labelled boundary partition.
    vector<pair<int,I>> T;
};
vector<Class> classes;
constexpr int STR=82,SIZE=46*STR;
using Law54=array<I,29*STR>;
struct Qlaw{int id,p,mult;Quad q;array<Law54,4> Z{};};
int choose_[10][10]={};
void classify(){
    vector<Labels> perms;
    array<int,3> r{0,1,2},c=r;
    do{do{for(int t=0;t<2;t++){
        Labels x;
        for(int i=0;i<9;i++)x[i]=t?3*c[i%3]+r[i/3]:3*r[i/3]+c[i%3];
        perms.push_back(x);
    }}while(next_permutation(c.begin(),c.end()));}while(next_permutation(r.begin(),r.end()));
    set<U> covered;
    Labels l{};
    auto rel=[&](const Labels&sigma){
        U v=0;for(int i=0;i<9;++i)for(int j=0;j<i;++j)
            if(l[sigma[i]]==l[sigma[j]])v|=pairmask(i,j);
        return v;
    };
    auto gen=[&](auto&&gen,int at,int k)->void{
        if(at==9){
            U v=rel(perms.front());
            if(covered.count(v))return;
            Class cl{l,v,k,{},{}};
            for(auto&sigma:perms){
                U a=rel(sigma);
                if(covered.insert(a).second)cl.copies.push_back(a);
            }
            classes.push_back(move(cl));return;
        }
        for(int i=0;i<=k;i++){
            l[at]=i;gen(gen,at+1,max(k,i+1));
        }
    };
    gen(gen,0,0);
    sort(classes.begin(),classes.end(),[](auto&a,auto&b){return a.levels>b.levels;});
    assert(covered.size()==21147&&classes.size()==442);
}
using Blocks=array<uint16_t,9>;
struct Plane{Blocks blocks;vector<pair<int,int>> counts;};
vector<Plane> planes;
void all_layers(){
    // Direct enumeration of all 262144 subsets on the 18 in-plane edges.
    map<Blocks,map<int,int>> all;
    for(unsigned bits=0;bits<(1<<18);bits++){
        int parent[15];iota(parent,parent+15,0);
        auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
        int used=0;
        for(unsigned a=bits;a;a&=a-1){
            int j=countr_zero(a);int i=j%9,v=j<9?9+i/3:12+i%3;
            used|=1<<(v-9);parent[root(i)]=root(v);
        }
        int group[15]={};Blocks b{};int n=0;
        for(int i=0;i<9;i++){
            int p=root(i);
            if(!group[p])group[p]=++n;
            b[group[p]-1]|=1<<i;
        }
        int iso=6-popcount(unsigned(used));
        ++all[b][iso*STR+popcount(bits)];
    }
    for(auto&[b,counts]:all)planes.push_back({b,{counts.begin(),counts.end()}});
    cout<<"independent layers="<<planes.size()<<" boundary classes="<<classes.size()<<endl;
}
void determine(Class&cl,int rank){
    // A boundary colouring of exact equality type pi allows connections
    // only inside a pi-block. Each internal component either misses all
    // ports (one q), or attaches to a nonempty subset of one such block.
    int ways[512][10]={};
    for(int t=1;t<512;t++){
        int size[9]={};
        for(unsigned r=t;r;r&=r-1)++size[cl.lab[countr_zero(r)]];
        for(int h=0;h<cl.levels;h++)for(int j=1;j<=size[h];j++)ways[t][j]+=choose_[size[h]][j];
    }
    U layer[16*STR]={};
    for(auto&pl:planes){
        // l*10+k for up to nine pendant edges.
        int a[2][100]={};int s=0,done=0,parts=0;a[0][0]=1;
        for(int t:pl.blocks){
            if(!t)break;
            int u=s^1;fill_n(a[u],100,0);
            for(int h=0;h<=parts;h++)for(int k=0;k<=done;k++){
                int p=h*10+k,x=a[s][p];if(!x)continue;
                a[u][p+10]+=x;
                for(int j=1;j<=9&&ways[t][j];j++)a[u][p+j]+=x*ways[t][j];
            }
            done+=popcount(unsigned(t));++parts;s=u;
        }
        assert(done==9);
        for(int i=0;i<=parts;i++)for(int j=0;j<=9;j++){
            int v=a[s][i*10+j];if(!v)continue;
            for(auto [base,cnt]:pl.counts)layer[base+i*STR+j]+=U(cnt)*v;
        }
    }
    vector<pair<int,U>> P;
    for(int i=0;i<16*STR;i++)if(layer[i])P.push_back({i,layer[i]});
    U square[31*STR]={};array<I,SIZE> cube{};
    for(auto [u,x]:P)for(auto [v,y]:P)square[u+v]+=x*y;
    for(int i=0;i<31*STR;i++)if(square[i])
        for(auto [u,x]:P)cube[i+u]+=I(square[i])*x;
    // Invert the refinement zeta transform, in decreasing block count.
    for(int h=0;h<rank;h++){
        auto&small=classes[h];int count=0;
        if(small.levels<=cl.levels)break;
        for(U v:small.copies)count+=!(v&~cl.key);
        if(count)for(auto [i,x]:small.T){assert(cube[i]>=count*x);cube[i]-=count*x;}
    }
    for(int i=0;i<SIZE;i++)if(cube[i]){
        int k=i%STR,l=i/STR,h=k+l+cl.levels-54;
        assert(0<=h&&h<=28);
        cl.T.push_back({i,cube[i]});
    }
}
int main(){
    for(int n=0;n<10;n++){
        choose_[n][0]=1;
        for(int k=1;k<=n;k++)choose_[n][k]=choose_[n-1][k-1]+choose_[n-1][k];
    }
    auto R=readreps("Gray");vector<Qlaw> W;int covered=0;
    for(int i=0;i<int(R.size());++i){
        Quad q=R[i].q;
        if(q[0]<27||(q[0]-27)/9!=(q[3]-27)/9)continue;
        for(int &x:q)x=(x-27)%9;
        for(int p=0;p<3;p++){
            W.push_back({i,p,R[i].mult,permq(q,p),{}});
            covered+=R[i].mult;
        }
    }
    assert(W.size()==15&&covered==1134);
    classify();all_layers();
    int j=0;
    for(auto&cl:classes){
        determine(cl,j++);
        for(auto&t:W){
            auto [a,b,c,d]=t.q;int n[4]={};
            for(U m:cl.copies)++n[bool(m&pairmask(a,b))+2*bool(m&pairmask(c,d))];
            for(int i=0;i<4;i++)if(n[i])
                for(auto [pos,z]:cl.T){
                    int k=pos%STR,h=pos/STR+cl.levels+k-54;
                    t.Z[i][h*STR+k]+=z*n[i];
                }
        }
        if(j%50==0)cout<<"classes="<<j<<" time="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    ofstream out("results/Gray.boundary.polys");
    Law54 total{};
    for(auto&t:W){
        Law54 Z{};
        for(int status=0;status<4;status++)for(int i=0;i<int(total.size());i++)if(t.Z[status][i]){
            Z[i]+=t.Z[status][i];
            out<<t.id<<" "<<t.p<<" "<<status<<" "<<i%STR<<" "<<i/STR<<" "<<dec(t.Z[status][i])<<"\n";
        }
        if(&t==&W.front())total=Z;
        assert(Z==total);
    }
    I nk=1;
    for(int k=0;k<=81;k++){
        I v=0;for(int h=0;h<=28;h++)v+=total[h*STR+k];
        assert(v==nk);nk=nk*(81-k)/(k+1);
    }
    cout<<"DONE boundary classes="<<j<<" records="<<W.size()<<" paired="<<covered
        <<" tree_count="<<dec(total[53])<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
