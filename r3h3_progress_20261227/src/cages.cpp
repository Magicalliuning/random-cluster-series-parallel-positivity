// Exhaustive incidence completions of the two depth-three trees at an ordered
// edge in a cubic bipartite graph of girth >=8, 30..36 vertices. This is NOT
// a random search. Column stabilizer orbit sizes recover all labelled rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <ctime>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;
using I=uint64_t;
using Row=array<int,3>;
using Fingerprint=array<I,36>;
inline U bit(int a){return 1u<<a;}
inline int first(U m){return countr_zero(m);}
struct Cages{
    int extra,h,n,t;
    U adj[18]={},rows[18]={};
    U masks[12][2048]={};
    vector<array<unsigned short,2048>> image;
    I mass=0,leaves=0,nodes=0,internal=0;
    I counts[13]={};
    map<Fingerprint,int> known;
    vector<I> bygroup;
    ofstream out;
    Cages(int x):extra(x),h(15+x),n(2*h),t(8+x),out("results/cages"+to_string(n)+".raw"){
        assert(x>=0&&x<=3&&out);
        // Column labels: 0..7 are the leaves of the second tree,
        // then x free columns, four parents of first-tree leaves, root, and
        // the two children of the opposite root. X-vertices are the rows.
        put(0,bit(t+4)|bit(t+5)|bit(t+6));
        for(int i=0;i<2;i++)put(i+1,bit(t+4)|bit(t+2*i)|bit(t+2*i+1));
        for(int i=0;i<4;i++)put(i+3,bit(t+5+i/2)|bit(2*i)|bit(2*i+1));
        int p[11];iota(p,p+11,0);
        do{
            for(int g=0;g<128;g++){
                for(int u=0;u<8;u++){
                    int a=u/4,b=u/2%2,c=u%2;
                    p[u]=4*(a^(g&1))+2*(b^(g>>(1+a)&1))+(c^(g>>(3+u/2)&1));
                }
                image.emplace_back();auto&z=image.back();z[0]=0;
                for(U m=1;m<bit(t);m++)z[m]=z[m&(m-1)]|bit(p[first(m)]);
            }
        }while(next_permutation(p+8,p+t));
    }
    void put(int i,U s){
        assert(popcount(s)==3);rows[i]=s;
        for(U u=s;u;u&=u-1){
            int a=first(u);assert(!(adj[a]&s));adj[a]|=s^bit(a);
        }
    }
    void undo(int i){
        U s=rows[i];for(U u=s;u;u&=u-1)adj[first(u)]^=s^bit(first(u));
        rows[i]=0;
    }
    U allowed(int a,U usable)const{
        U no=bit(a)|adj[a];for(U s=adj[a];s;s&=s-1)no|=adj[first(s)];
        return usable&~no;
    }
    // Isomorphism invariants are used only for selecting candidate examples.
    // The independent orbit-mass test has to prove that the list suffices.
    void emit(int stabilizer){
        assert(image.size()%stabilizer==0);
        I mu=image.size()/stabilizer;mass+=mu;++leaves;
        U X[18]={};
        for(int i=0;i<h;i++){
            assert(popcount(rows[i])==3&&popcount(adj[i])==6);
            for(int j=0;j<i;j++)if(rows[i]&rows[j])X[i]|=bit(j),X[j]|=bit(i);
        }
        Fingerprint f{};
        for(int side=0;side<2;side++){
            auto* S=side?X:adj;
            for(int i=0;i<h;i++){
                I a=0;int w=0;
                for(int j=0;j<h;j++)if(j!=i&&!(S[i]&bit(j))){
                    int c=popcount(S[i]&S[j]);a+=I(1)<<(4*c);w+=c*c;
                }
                assert(popcount(S[i])==6);f[side*h+i]=a|(I(w)<<36);
            }
        }
        sort(f.begin(),f.begin()+n);
        auto [w,fresh]=known.emplace(f,int(known.size()));
        if(fresh){
            bygroup.push_back(0);
            out<<"GRAPH "<<w->second;
            for(int i=0;i<h;i++)out<<" "<<rows[i];
            out<<"\n";
        }
        bygroup[w->second]+=mu;
    }
    // Add one complete row. No new pair in the point graph may already
    // have distance 1 or 2; these correspond exactly to a C4 or a C6.
    void dfs(int depth,const vector<int>&stab){
        ++nodes;++counts[depth];
        if(depth==t){emit(stab.size());return;}
        int base=depth<8?t+depth/2:-1;
        U open=0;
        for(int j=0;j<t;j++)if(popcount(adj[j])<6)open|=bit(j);
        U opt=base>=0?allowed(base,open):open;
        if(popcount(opt)<(base>=0?2:3))return;
        auto extend=[&](U choice){
            vector<int> next;
            if(stab.size()>1){
                for(int z:stab){
                    U m=image[z][choice];
                    if(m<choice)return;
                    if(m==choice)next.push_back(z);
                }
                assert(!next.empty());
            }
            put(7+depth,choice|(base>=0?bit(base):0));++internal;
            dfs(depth+1,stab.size()==1?stab:next);
            undo(7+depth);
        };
        for(U a=opt;a;a&=a-1){
            int i=first(a);
            for(U b=allowed(i,a&(a-1));b;b&=b-1){
                int j=first(b);U s=bit(i)|bit(j);
                if(base>=0)extend(s);
                else for(U c=allowed(j,b&(b-1));c;c&=c-1)extend(s|bit(first(c)));
            }
        }
    }
    void run(){
        vector<int> group(image.size());iota(group.begin(),group.end(),0);
        dfs(0,group);
        out<<"MASS "<<n<<" "<<image.size()<<" "<<mass<<" "<<leaves<<" "<<nodes;
        for(I x:bygroup)out<<" "<<x;
        out<<"\n";out.flush();
        cout<<"CAGES n="<<n<<" group="<<image.size()<<" mass="<<mass
           <<" leaf_orbits="<<leaves<<" nodes="<<nodes<<" invariants="<<known.size()
           <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    for(int n=stoi(argv[1]);n<=stoi(argv[2]);n+=2){
        assert(n>=30&&n<=36&&!(n%2));Cages(n/2-15).run();
    }
}
