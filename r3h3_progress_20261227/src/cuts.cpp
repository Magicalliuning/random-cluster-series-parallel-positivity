// Enumerate small bonds through their smaller connected shore.
// Zero ambiguity on equal-size shores: keep the shore containing vertex 0.
#include "graph.hpp"
struct Bonds {
    const Graph &g;
    int K,limit;
    long long nodes=0;
    vector<Bits>shores[20];
    vector<vector<uint64_t>>rows[20];
    Bonds(const Graph& g,int k,int lim):g(g),K(k),limit(lim){}
    bool connected(Bits s){
        Bits todo=B(low(s));s^=todo;
        while(todo){
            int x=low(todo);todo&=todo-1;
            Bits nh=g.nb[x]&s;
            todo|=nh;s^=nh;
        }
        return !s;
    }
    void dfs(Bits in,Bits front,Bits forbidden,int n,int cut,int forced){
        if(forced>K)return;
        ++nodes;
        if(cut<=K&&(2*n<g.n||(in&1))&&connected(g.all^in))shores[cut].push_back(in);
        if(n>=limit)return;
        // A future inside vertex can lower the cut by at most three.
        if(cut>K+3*(limit-n))return;
        while(front){
            int x=low(front);Bits t=B(x);front^=t;
            int a=pop(g.nb[x]&in);
            dfs(in|t,front|(g.nb[x]&~(in|forbidden)),forbidden,n+1,cut+3-2*a,forced+pop(g.nb[x]&forbidden));
            forbidden|=t;forced+=a;
            if(forced>K)break;
        }
    }
    void enumerate(){
        for(int i=0;i<g.n;i++)dfs(B(i),g.nb[i]&~(B(i)-1),B(i)-1,1,3,pop(g.nb[i]&(B(i)-1)));
        for(int k=1;k<=K;k++){
            auto &c=shores[k];size_t words=(c.size()+63)/64;
            rows[k].assign(g.n,vector<uint64_t>(words));
            for(size_t i=0;i<c.size();++i)for(Bits t=c[i];t;t&=t-1)
                rows[k][low(t)][i/64]|=1ULL<<(i%64);
        }
    }
    pair<int,int> lead(Quad q){
        auto[a,b,c,d]=q;
        for(int k=1;k<=K;k++){
            auto&r=rows[k];
            int count=0;
            for(size_t j=0;j<r[0].size();j++)
                count+=__builtin_popcountll((r[a][j]^r[b][j])&(r[c][j]^r[d][j]));
            if(count)return {k,count};
        }
        return {0,0};
    }
};
#ifndef BONDS_LIBRARY
int main(int argc,char**argv){
    for(int i=1;i<argc;i++){
        string name=argv[i];Graph g(name);
        auto reps=readreps(name);
        // Defaults enumerate to n/2. Only the listed larger graphs use a
        // reduced cap, as certified by flow.py.
        int k=8,lim=g.n/2;
        if(name=="Tutte12Cage"||name=="Harries"){k=9;lim=15;}
        if(name=="Foster"){k=10;lim=18;}
        if(name=="Gray"){k=9;lim=16;}

        assert(g.n<=36||lim<g.n/2);
        Bonds C(g,k,lim);C.enumerate();
        ofstream out("results/"+name+".high");
        long long cover=0,missing=0,by[20]={};int mc=0,mx=0;
        for(auto&r:reps)for(int j=0;j<3;j++){
            auto q=permq(r.q,j);auto [u,v]=C.lead(q);
            if(!u)missing+=r.mult;
            else cover+=r.mult;
            by[u]+=r.mult;
            mc=max(mc,v);mx=max(mx,u);
            for(int x:q)out<<x<<" ";
            out<<r.mult<<" "<<u<<" "<<v<<"\n";
        }
        cout<<name<<" limit="<<lim<<" K="<<k<<" nodes="<<C.nodes<<" paired="<<cover<<" missing="<<missing<<" maxK="<<mx<<" maxCount="<<mc<<" bonds/coverage=";
        for(int j=1;j<=k;j++)cout<<j<<":"<<C.shores[j].size()<<"/"<<by[j]<<" ";
        cout<<endl;
        if(missing)return 3;
    }
}
#endif
