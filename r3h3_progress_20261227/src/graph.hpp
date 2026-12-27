#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <vector>
#include <string>
#include <stdexcept>
#include <numeric>
#include <set>
#include <map>
#include <utility>
using namespace std;
using Bits=__uint128_t;
inline Bits B(int x){return Bits(1)<<x;}
inline int pop(Bits a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
inline int low(Bits a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
using Quad=array<int,4>;
constexpr int MX=127;
struct Graph{
    int n,m,diam=0,girth=999;
    Bits all,nb[MX]={},shell[MX][MX]={};
    int d[MX][MX],s[MX][MX]={};
    vector<pair<int,int>> e;
    vector<int>adj[MX];
    Graph(string name){
        ifstream f("data/"+name+".in");
        if(!(f>>n>>m)||n<4||n==12||n>=MX||m*2!=3*n)throw runtime_error("graph header");
        all=B(n)-1;
        int a,b;
        while(f>>a>>b){
            assert(0<=a&&a<b&&b<n&&!(nb[a]&B(b)));
            nb[a]|=B(b);nb[b]|=B(a);
            adj[a].push_back(b);adj[b].push_back(a);
            e.emplace_back(a,b);
        }
        assert(int(e.size())==m);
        for(int k=0;k<n;k++){
            assert(pop(nb[k])==3);
            fill(d[k],d[k]+n,-1);
            int q[MX]={k},p[MX],len=1;
            d[k][k]=0;s[k][k]=1;p[k]=-1;
            for(int i=0;i<len;++i){
                int x=q[i];shell[k][d[k][x]]|=B(x);
                for(int y:adj[x]){
                    if(d[k][y]<0){
                        d[k][y]=d[k][x]+1;p[y]=x;
                        q[len++]=y;
                    }else{
                        assert((d[k][x]^d[k][y])&1);
                        if(p[y]!=x&&p[x]!=y)girth=min(girth,d[k][x]+d[k][y]+1);
                    }
                    if(d[k][y]==d[k][x]+1)s[k][y]+=s[k][x];
                }
                diam=max(diam,d[k][x]);
            }
            assert(len==n);
        }
        assert(girth>=6);
    }
    int sep(Quad Q)const{
        int best=0;
        for(int i=1;i<=3;++i){
            int a=d[Q[0]][Q[i]],b=d[Q[i%3+1]][Q[(i+1)%3+1]];
            best=max(best,100*min(a,b)+a+b);
        }
        return best;
    }
};
struct Rep{Quad q;int mult;};
inline vector<Rep> readreps(string name){
    ifstream f("data/"+name+".reps");vector<Rep>r;
    Rep a;while(f>>a.q[0]>>a.q[1]>>a.q[2]>>a.q[3]>>a.mult)r.push_back(a);
    if(!r.size())throw runtime_error("no reps");
    return r;
}
inline Quad permq(Quad q,int i){
    if(i==1)swap(q[1],q[2]);
    if(i==2)swap(q[1],q[3]);
    return q;
}
