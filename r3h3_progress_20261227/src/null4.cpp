#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <vector>
using namespace std;
using M=uint64_t;
int idx(int a,int b){if(a>b)swap(a,b);return b*(b-1)/2+a;}
M bit(int a){return M(1)<<a;}
struct Conn{int k;M connected;};
void verify(int n,M g){
    const int pairs=n*(n-1)/2;
    int D[21][45][45]={};
    vector<pair<int,int>> E;
    for(int j=1;j<n;++j)for(int i=0;i<j;++i)
        if(g&bit(idx(i,j)))E.emplace_back(i,j);
    int m=E.size();assert(m==n+3&&m<=13&&popcount(g)==m);
    // Build components from scratch for each colour, as an independent check.
    auto read=[&](unsigned t){
        unsigned labels[10];for(int i=0;i<n;++i)labels[i]=i;
        int k=n;
        for(;t;t&=t-1){
            auto [a,b]=E[countr_zero(t)];auto u=labels[a],v=labels[b];
            if(u!=v){--k;for(int i=0;i<n;++i)if(labels[i]==v)labels[i]=u;}
        }
        M z=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i)if(labels[i]==labels[j])z|=bit(idx(i,j));
        return Conn{k,z};
    };
    assert(read((1u<<m)-1).k==1);
    for(int t=0;t<1<<(m-1);++t){
        auto [k,A]=read(t);auto [l,B]=read(((1u<<m)-1)^t);
        M same=A^B;
        for(M r=same;r;r&=r-1)for(M u=r;u;u&=u-1){
            int i=countr_zero(r),j=countr_zero(u);
            D[k+l][i][j]+=((A>>i)^(A>>j))&1?-1:1;
        }
    }
    for(int h=0;h<=2*n;++h)for(int a=0;a<pairs;++a)for(int b=a;b<pairs;++b)
        if(D[h][a][b]<0){
            cerr<<"NEGATIVE_RAW "<<n<<" "<<g<<" "<<h<<" "<<a<<" "<<b<<" "<<D[h][a][b]<<endl;
            exit(1);
        }
}
int main(){
    ifstream F("results/null4.list");
    int n;M g;long long counts[11]={};
    while(F>>n>>g){
        assert(n==9||n==10);
        verify(n,g);counts[n]++;
    }
    for(int j:{9,10}){
        assert(counts[j]>0);int r=j*(j-1)/2;
        cout<<"n="<<j<<" graphs="<<counts[j]<<" assignments="<<(counts[j]<<(j+3))
            <<" event_pairs="<<counts[j]*r*(r+1)/2<<" negatives=0"<<endl;
    }
}
