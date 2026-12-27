#define BONDS_LIBRARY
#include "cuts.cpp"
// Next-to-leading coefficient of the high-activity expansion. 3-edge
// connectivity is checked before using the simplified formula.
int bridge_count(const Graph&g,Bits shore){
    int disc[MX]={},lo[MX]={},time=0,bridges=0;
    auto dfs=[&](auto&&dfs,int x,int father)->void{
        disc[x]=lo[x]=++time;
        for(int y:g.adj[x])if(y!=father&&((shore>>x^shore>>y)&1)==0){
            if(!disc[y]){
                dfs(dfs,y,x);lo[x]=min(lo[x],lo[y]);
                if(lo[y]>disc[x])++bridges;
            }else lo[x]=min(lo[x],disc[y]);
        }
    };
    dfs(dfs,low(shore),-1);dfs(dfs,low(g.all^shore),-1);
    assert(time==g.n);
    return bridges;
}
int main(int argc,char**argv){
    for(int i=1;i<argc;++i){
        string name=argv[i];Graph g(name);auto reps=readreps(name);
        ifstream h("results/"+name+".high");
        vector<pair<int,int>> data;
        int kmax=0;
        for(auto r:reps)for(int p=0;p<3;++p){
            Quad q;int m,k,b;h>>q[0]>>q[1]>>q[2]>>q[3]>>m>>k>>b;
            assert(h&&q==permq(r.q,p)&&m==r.mult&&k>0&&b>0);
            kmax=max(kmax,k);data.emplace_back(k,b);
        }
        int lim=g.n/2;
        if(name=="Tutte12Cage"){assert(kmax==9);lim=9;}
        if(name=="Foster"){assert(kmax==10);lim=14;}
        if(name=="Harries"){assert(kmax==9);lim=11;}
        int K=kmax+2;
        Bonds C(g,K,lim);C.enumerate();
        assert(C.shores[1].empty()&&C.shores[2].empty());
        vector<vector<int>> bridges(kmax+1);
        for(int k=1;k<=kmax;++k)
            for(Bits s:C.shores[k])bridges[k].push_back(bridge_count(g,s));
        ofstream out("results/"+name+".high2");
        int rid=0,largest=0,peakH=0;long long paired=0;
        for(auto r:reps)for(int p=0;p<3;++p){
            auto [a,b,c,d]=permq(r.q,p);
            auto [k,bonds]=data[rid++];int n[3]={},v=0;
            for(int x=0;x<3;++x){
                auto&R=C.rows[k+x];
                for(size_t w=0;w<R[0].size();++w){
                    uint64_t m=(R[a][w]^R[b][w])&(R[c][w]^R[d][w]);
                    n[x]+=popcount(m);
                    if(!x)for(uint64_t t=m;t;t&=t-1)v+=bridges[k][64*w+countr_zero(t)];
                }
            }
            assert(n[0]==bonds);paired+=r.mult;
            largest=max(largest,n[2]);peakH=max(peakH,v);
            out<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<r.mult<<" "<<k<<" "<<n[0]<<" "<<n[1]<<" "<<n[2]<<" "<<v<<"\n";
        }
        cout<<name<<" limit="<<lim<<" K="<<K<<" nodes="<<C.nodes<<" paired="<<paired<<" maxN2="<<largest<<" maxH="<<peakH<<" allbonds=";
        for(int k=1;k<=K;k++)cout<<C.shores[k].size()<<",";
        cout<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
