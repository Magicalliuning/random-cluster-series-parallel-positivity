#pragma once
#include "graph.hpp"
#include <cmath>
#include <ctime>
#include <cstring>
#include <unordered_set>
#include <unordered_map>
#include <quadmath.h>
// Based on the local rc_wave4.c transfer: labelled partitions of the live
// vertices, canonical four-bit labels, and separate skip and take maps.
// Here a state produces all 15 terminal partitions, hence all three pairings.
using Real=__float128;
using U=uint64_t;
inline U mix64(U x) {
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
using Edge=pair<int,int>;
struct Plan{
    struct P {
        U done,bound;
        double cost;
        int parent,v;
    };
    const Graph&g;
    Quad q;
    vector<Edge> edges;
    int width=0;
    Plan(const Graph &g,Quad q,int beam):g(g),q(q){
        assert(g.n<64);
        U mark=0;for(int x:q)mark|=1ULL<<x;
        U avail=g.all^mark;
        vector<vector<P>> layer(g.n-3);
        layer[0].push_back({0,0,0.,-1,-1});
        double f[64]={1};for(int i=1;i<64;++i)f[i]=f[i-1]*(i>=7?3.72:2.62);
        vector<int> table;
        int cap=1;while(cap<beam*64)cap*=2;
        table.resize(cap);
        for(int i=0;i<g.n-4;++i){
            auto&cur=layer[i];auto &dst=layer[i+1];
            fill(table.begin(),table.end(),-1);
            dst.reserve(cur.size()*12);
            for(int j=0;j<int(cur.size());j++){
                auto [done,bound,cost,par,last]=cur[j];
                U rest=avail&~done;
                U cand=rest;
                if(i>0){
                    cand=bound;
                    for(U t=bound;t;t&=t-1)cand|=g.nb[__builtin_ctzll(t)];
                    cand&=rest;
                    if(!cand)cand=rest;
                }
                for(U t=cand;t;t&=t-1){
                    int v=__builtin_ctzll(t);U step=done|(1ULL<<v);
                    U b=(bound|U(g.nb[v]))&~step;
                    int a=popcount(b),z=popcount(bound),r=popcount(U(g.nb[v])&bound);
                    if(a>z+1&&i>0&&(rest&bound))continue;
                    double w=cost+(f[a]+.35*f[z]*(r+1)+.025*f[a]*popcount(b&mark))*(1.+.055*i);
                    size_t h=mix64(step)&(cap-1);
                    while(table[h]!=-1&&dst[table[h]].done!=step)h=(h+1)&(cap-1);
                    int &x=table[h];
                    if(x<0){x=dst.size();dst.push_back({step,b,w,j,v});}
                    else if(w<dst[x].cost)dst[x]={step,b,w,j,v};
                }
            }
            if(dst.empty())throw runtime_error("beam empty");
            auto lt=[](const P&x,const P&y){return x.cost!=y.cost?x.cost<y.cost:x.done<y.done;};
            if(int(dst.size())>beam){nth_element(dst.begin(),dst.begin()+beam,dst.end(),lt);dst.resize(beam);}
            if(i==g.n-5)sort(dst.begin(),dst.end(),lt);
        }
        vector<int>ord;
        for(int i=g.n-4,j=0;i>0;--i){auto&p=layer[i][j];ord.push_back(p.v);j=p.parent;}
        reverse(ord.begin(),ord.end());
        U done=0,touched=0;
        for(int v:ord){
            U rem=U(g.nb[v])&~done;
            for(U t:{rem&touched,rem&~touched})while(t){
                edges.emplace_back(v,__builtin_ctzll(t));t&=t-1;
            }
            done|=1ULL<<v;touched|=rem;
        }
        for(auto [a,b]:g.e)if((mark>>a&1)&&(mark>>b&1))edges.emplace_back(a,b);
        assert(int(edges.size())==g.m);
        U live=0;int degree[64]={};
        for(auto [a,b]:edges){
            live|=(1ULL<<a)|(1ULL<<b);width=max(width,popcount(live));
            for(int x:{a,b})if(++degree[x]==3&&!(mark>>x&1))live^=1ULL<<x;
        }
        assert(live==mark);
    }
};
struct Step{int a,b;}; // b is negative (~index) exactly for a cycle take.
struct Index {
    vector<int>slot;
    vector<U> out;
    Index(size_t limit){
        size_t n=16;while(n<3*limit)n*=2;
        slot.assign(n,-1);out.reserve(2*limit);
    }
    int put(U key){
        size_t h=mix64(key)&(slot.size()-1);
        while(slot[h]>=0){
            if(out[slot[h]]==key)return slot[h];
            h=(h+1)&(slot.size()-1);
        }
        int i=out.size();slot[h]=i;out.push_back(key);return i;
    }
};
struct DAG{
    vector<vector<Step>> layers;
    vector<array<int,3>> cls;
    vector<U> final_keys;
    vector<int> final_live;
    int peak=1,width=0;
    long long nodes=0;
    DAG(const Plan&P,int maxw=14,int cap=1300000,U extra=0){
        if(P.width>maxw||P.width>16)throw runtime_error("width exceeds cap: "+to_string(P.width));
        width=P.width;
        vector<U> keys{0};vector<int>live;
        int deg[64]={};bool keep[64]={};
        for(int v:P.q)keep[v]=true;
        for(U m=extra;m;m&=m-1)keep[__builtin_ctzll(m)]=true;
        for(auto [u,v]:P.edges){
            int old=live.size();
            auto add=[&](int x){
                int j=find(live.begin(),live.end(),x)-live.begin();
                if(j==int(live.size())){
                    live.push_back(x);
                    width=max(width,int(live.size()));
                    if(width>maxw||width>16)throw runtime_error("terminal width");
                }
                ++deg[x];return j;
            };
            int ix=add(u),iy=add(v);
            int pick[16],w=0;
            vector<int> nxt;
            for(int j=0;j<int(live.size());++j){
                int x=live[j];
                if(deg[x]<3||keep[x]){pick[w++]=j;nxt.push_back(x);}
            }
            auto&steps=layers.emplace_back(keys.size());
            Index tab(keys.size());
            nodes+=keys.size();if(nodes>24000000)throw runtime_error("DAG limit");
            for(int s=0;s<int(keys.size());++s){
                U k=keys[s];uint8_t a[16];
                for(int i=0;i<old;++i)a[i]=(k>>(4*i))&15;
                for(int i=old;i<int(live.size());++i)a[i]=i;
                auto canon=[&](){
                    uint8_t id[16];memset(id,255,16);int c=0;U x=0;
                    for(int j=0;j<w;++j){
                        int r=a[pick[j]];if(id[r]==255)id[r]=c++;
                        x|=U(id[r])<<(4*j);
                    }
                    return x;
                };
                int i=tab.put(canon());int x=a[ix],y=a[iy];
                if(x==y){steps[s]={i,~i};continue;}
                for(int j=0;j<w;++j)if(a[pick[j]]==y)a[pick[j]]=x;
                steps[s]={i,tab.put(canon())};
            }
            keys.swap(tab.out);live.swap(nxt);
            peak=max(peak,int(keys.size()));
            if(peak>cap)throw runtime_error("state limit");
        }
        assert(live.size()==size_t(count(keep,keep+64,true)));
        final_keys=keys;final_live=live;
        for(U k:keys){
            array<int,3> c;
            int a[64]={};
            for(int i=0;i<int(live.size());i++)a[live[i]]=(k>>(4*i))&15;
            for(int p=0;p<3;p++){
                auto [x,y,z,w]=permq(P.q,p);c[p]=(a[x]==a[y])+2*(a[z]==a[w]);
            }
            cls.push_back(c);
        }
    }
    array<array<Real,4>,3> direct(Real q,Real t)const{
        vector<Real>a(peak),b(peak);a[0]=1;
        for(size_t i=0;i<layers.size();++i){
            size_t size=i+1<layers.size()?layers[i+1].size():cls.size();
            fill_n(b.begin(),size,0);
            for(size_t j=0;j<layers[i].size();++j){
                auto [s,h]=layers[i][j];b[s]+=a[j];
                if(h<0)b[~h]+=a[j]*(t*q);else b[h]+=a[j]*t;
            }
            a.swap(b);
        }
        array<array<Real,4>,3>Z{};
        for(int p=0;p<3;p++)for(size_t j=0;j<cls.size();++j)Z[p][cls[j][p]]+=a[j];
        return Z;
    }
};
// Integer array indexed by h*64+k stores coefficient [q^h t^k] after
// normalization by q^|V|. Only used for n<=36, so 2^54 is an upper bound.
constexpr int NCO=64*20;
using Poly=array<U,NCO>;
using Law=array<array<Poly,4>,3>;
struct Packed{
    vector<uint16_t> idx;
    vector<U> val;
    vector<int> ptr;
    void init(int size,size_t terms){
        idx.clear();val.clear();ptr.clear();
        idx.reserve(terms);val.reserve(terms);ptr.reserve(size+1);
    }
};
struct Incoming{int src,next,shift;};
inline Packed terminal_polynomials(const DAG&D,long long&work){
    assert(D.layers.size()<=54);
    Packed a,b;a.ptr={0,1};a.idx={0};a.val={1};
    U scratch[NCO]={};uint16_t touched[NCO];
    vector<int> head;vector<Incoming> in;
    for(size_t i=0;i<D.layers.size();++i){
        size_t size=i+1<D.layers.size()?D.layers[i+1].size():D.cls.size();
        head.assign(size,-1);in.clear();in.reserve(2*D.layers[i].size());
        for(int j=0;j<int(D.layers[i].size());++j){
            auto [s,h]=D.layers[i][j];
            auto link=[&](int to,int shift){
                in.push_back({j,head[to],shift});head[to]=in.size()-1;
            };
            link(s,0);if(h<0)link(~h,65);else link(h,1);
        }
        if(a.idx.size()>64000000)throw runtime_error("term cap");
        b.init(size,2*a.idx.size());work+=a.idx.size();
        for(size_t j=0;j<size;++j){
            int cnt=0;b.ptr.push_back(b.val.size());
            for(int z=head[j];z>=0;z=in[z].next){
                auto [s,ignore,shift]=in[z];
                for(int l=a.ptr[s];l<a.ptr[s+1];++l){
                    int ix=a.idx[l]+shift;
                    assert(ix<NCO);
                    if(!scratch[ix])touched[cnt++]=ix;
                    scratch[ix]+=a.val[l];
                }
            }
            for(int u=0;u<cnt;++u){
                int ix=touched[u];b.idx.push_back(ix);b.val.push_back(scratch[ix]);scratch[ix]=0;
            }
        }
        b.ptr.push_back(b.val.size());swap(a,b);
    }
    return a;
}
inline void polynomial(const DAG &D,Law &Z,long long&work){
    auto a=terminal_polynomials(D,work);
    for(int p=0;p<3;++p)for(int j=0;j<int(D.cls.size());++j)for(int z=a.ptr[j];z<a.ptr[j+1];++z)
        Z[p][D.cls[j][p]][a.idx[z]]+=a.val[z];
    for(int p=0;p<3;++p){
        U cnt=0;for(auto &c:Z[p])for(U v:c)cnt+=v;
        assert(cnt==(1ULL<<D.layers.size()));
    }
}
