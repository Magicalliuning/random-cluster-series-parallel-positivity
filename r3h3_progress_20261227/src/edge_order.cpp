// Greedy beam search for small edge cutwidth with no pinned terminals.
// The search hints affect running time only. All orders independently checked.
#include "graph.hpp"
#include <cmath>
#include <random>
struct Node { Bits V,front; int prev,end,w,peak;double cost; };
void search(string name,int beam,int seed){
    Graph g(name);mt19937 rng(seed);
    double T[MX*2];for(int i=0;i<2*MX;i++)T[i]=pow(2.5,i);
    vector<vector<Node>> L(g.n+1);
    L[0].push_back({0,0,-1,-1,0,0,0.});
    for(int h=1;h<=g.n;h++){
        auto&a=L[h];
        auto&prev=L[h-1];
        vector<int> ht;
        size_t cap=1;while(cap<size_t(beam)*512)cap*=2;
        ht.resize(cap,-1);
        for(int i=0;i<(int)prev.size();i++){
            auto [V,f,par,last,w,m,cost]=prev[i];Bits b=h==1?g.all:f;
            if(seed==0&&h==1)b=1;
            while(b){
                int v=low(b);b&=b-1;
                int t=w+3-2*pop(V&g.nb[v]);
                Bits d=V|B(v),nf=(f|g.nb[v])&~d;
                uint64_t hsh=uint64_t(d)*0xad36959cb95b136dULL + uint64_t(d>>64)*0x9e3779b97f4a7c15ULL;
                size_t j=(hsh^(hsh>>32))&(cap-1);
                while(ht[j]!=-1&&a[ht[j]].V!=d)j=(j+1)&(cap-1);
                Node node{d,nf,i,v,t,max(m,t),cost+T[t]*(1.+(seed?(rng()&1023)*.0002:0))};
                if(ht[j]==-1){ht[j]=a.size();a.push_back(node);}
                else if(a[ht[j]].cost>node.cost)a[ht[j]]=node;
            }
        }
        auto cmp=[](const Node&x,const Node&y){return x.cost!=y.cost?x.cost<y.cost:x.V<y.V;};
        if(a.size()>size_t(beam)){
            nth_element(a.begin(),a.begin()+beam,a.end(),cmp);
            a.resize(beam);
        }
        sort(a.begin(),a.end(),cmp);
        a.shrink_to_fit();
    }
    vector<int> ord;
    long double work=0;
    int id=0;
    for(int k=g.n;k>=1;k--){
        auto v=L[k][id];work+=ldexp(1.L,v.w);
        ord.push_back(v.end);id=v.prev;
    }
    reverse(ord.begin(),ord.end());
    cout<<"EDGE_ORDER "<<name<<" peak="<<L.back()[0].peak<<" work="<<double(work)<<" seed="<<seed<<" beam="<<beam<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    ofstream out("check/"+name+"."+to_string(beam)+"."+to_string(seed)+".order");
    for(auto v:ord)out<<v<<"\n";
}
int main(int argc,char**argv){
    if(argc<4)return 2;
    for(int i=3;i<argc;i++)search(argv[i],stoi(argv[1]),stoi(argv[2]));
}
