// Generate a random partial linear space with point degrees 3, line size 3,
// and no Berge triangles. Seeded randomized backtracking, not uniform.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
int h; uint32_t adj[24];
using Triple=array<int,3>;
Triple lines[24];
mt19937 rng;
long long nodes,limit;
uint32_t bit(int x){return 1u<<x;}
bool dfs(int level,int next){
    if (++nodes>limit)return false;
    if(level==h)return true;
    int u=-1;uint32_t open=0;
    for(int i=0;i<h;++i)if(popcount(adj[i])<6){
        open|=bit(i);
        if(u<0||popcount(adj[i])>popcount(adj[u]))u=i;
    }
    uint32_t ok[24];
    for(int i=0;i<h;++i) {
        uint32_t bad=bit(i)|adj[i],m=adj[i];
        while(m){int j=countr_zero(m);m&=m-1;bad|=adj[j];}
        ok[i]=open&~bad;
        if((open&bit(i))&&popcount(ok[i])<6-popcount(adj[i]))return false;
    }
    if(u==next)++next;
    vector<Triple>cand;
    for(int i=0;i<=next&&i<h;++i)if(ok[u]&bit(i))
        for(int j=i+1;j<=next+(i==next)&&j<h;++j)
            if(ok[i]&ok[u]&bit(j))cand.push_back({u,i,j});
    shuffle(cand.begin(),cand.end(),rng);
    for(auto l:cand){
        uint32_t mask=bit(l[0])|bit(l[1])|bit(l[2]);
        for(auto v:l)adj[v]|=mask^bit(v);
        lines[level]=l;
        if(dfs(level+1,max(next,l[2]+1)))return true;
        for(auto v:l)adj[v]^=mask^bit(v);
        if(nodes>limit)return false;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    h=stoi(argv[1])/2;if(h<15||h>20)return 2;
    rng.seed(stoul(argv[2]));limit=stoll(argv[3]);
    bool success=dfs(0,0);
    cerr<<"n="<<2*h<<" nodes="<<nodes<<" found="<<success<<endl;
    if(!success)return 1;
    for(int i=0;i<h;++i)for(int v:lines[i])cout<<v<<" "<<h+i<<"\n";
}
