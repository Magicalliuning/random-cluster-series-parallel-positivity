// Enumerate leading overlap trees independently of the random-cluster DP.
#include "graph.hpp"
#include <chrono>
#include <limits>
struct Path{Bits vertices;int fin;};
struct Counter{
    const Graph &g;
    map<array<int,3>,vector<Path>> paths;
    Counter(const Graph& G):g(G){}
    void dfs(int u,int b,int left,Bits verts,vector<Path>&r){
        if(left<g.d[u][b])return;
        if(u==b){if(!left)r.push_back({verts,b});return;}
        for(Bits a=g.nb[u]&~verts;a;a&=a-1)dfs(low(a),b,left-1,verts|B(low(a)),r);
    }
    const vector<Path>& get(int u,int v,int l){
        if(u>v)swap(u,v);
        auto [it,inserted]=paths.try_emplace({u,v,l});
        if(inserted)dfs(u,v,l,B(u),it->second);
        return it->second;
    }
    long long at(Quad q,int L){
        long long sum=0;
        for(int sw=0;sw<2;sw++){
            auto [a,b,c,d]=q;
            for(int i=g.d[a][c];i<=L-1-g.d[b][d];i+=2){
                auto &p=get(a,c,i);
                for(int j=g.d[b][d];j<=L-1-i;j+=2){
                    auto &r=get(b,d,j);
                    int k=L-i-j;
                    if(k>g.diam)continue;
                    // Called with L increasing. At the first success, no shorter
                    // bridge exists between disjoint arms. A shortest bridge
                    // cannot hit either arm in its interior.
                    for(auto l:p)for(auto h:r){
                        if(l.vertices&h.vertices)continue;
                        for(Bits u=l.vertices;u;u&=u-1){
                            int x=low(u);
                            for(Bits v=h.vertices&g.shell[x][k];v;v&=v-1)sum+=g.s[x][low(v)];
                        }
                    }
                }
            }
            swap(q[2],q[3]);
        }
        return sum;
    }
    pair<int,long long> lead(Quad q){
        auto [a,b,c,d]=q;
        int base=1+min(g.d[a][c]+g.d[b][d],g.d[a][d]+g.d[b][c]);
        for(int L=base;L<g.n;L++){
            long long n=at(q,L);
            if(n)return {L,n};
        }
        throw runtime_error("no overlap tree");
    }
    int geoshare(Quad q,int L,int &best,int &leading){
        auto [a,b,c,d]=q;
        auto &p=get(a,b,g.d[a][b]);auto &r=get(c,d,g.d[c][d]);
        int shared=0;leading=0;best=0;
        assert(int(p.size())==g.s[a][b]&&int(r.size())==g.s[c][d]);
        for(auto x:p)for(auto y:r){
            Bits inter=x.vertices&y.vertices;int both=0;
            // Each geodesic is induced. An edge of the intersection lies on both.
            for(Bits u=inter;u;u&=u-1)both+=pop(g.nb[low(u)]&inter);
            both/=2;
            if(!both)continue;
            ++shared;best=max(best,both);
            int edges=g.d[a][b]+g.d[c][d]-both;
            if(edges==L&&pop(x.vertices|y.vertices)==1+edges)++leading;
        }
        return shared;
    }
};
#ifndef ENDS_LIBRARY
int main(int argc,char**argv){
    for(int i=1;i<argc;++i){
        string name=argv[i];Graph g(name);
        auto reps=readreps(name);Counter C(g);
        ofstream out("results/"+name+".low");
        long long cover=0,diff[3]={},ngeo=0,nohit=0,partial=0;
        int lo=g.n,hi=0;long long maxcnt=0;
        for(auto &r:reps)for(int k=0;k<3;++k){
            auto q=permq(r.q,k);auto [a,b,c,d]=q;
            auto [L,w]=C.lead(q);
            int D=g.d[a][b]+g.d[c][d],mx,lead;
            int sh=C.geoshare(q,L,mx,lead);
            assert(w>=lead&&(!sh||L<D));
            int x=r.mult;
            cover+=x;diff[1+(L>D)-(L<D)]+=x;
            if(sh)ngeo+=x;
            if(!lead)nohit+=x;
            if(lead&&lead<w)partial+=x;
            maxcnt=max(maxcnt,w);
            lo=min(lo,L);hi=max(hi,L);
            out<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<x<<" "<<D<<" "<<L<<" "<<w<<" "<<sh<<" "<<mx<<" "<<lead<<"\n";
        }
        cout<<name<<" paired="<<cover<<" L="<<lo<<".."<<hi<<" maxcnt="<<maxcnt<<" <,=,>D="<<diff[0]<<","<<diff[1]<<","<<diff[2]<<" geoshare="<<ngeo<<" no_geodesic_leader="<<nohit<<" mixed="<<partial<<endl;
    }
}
#endif
