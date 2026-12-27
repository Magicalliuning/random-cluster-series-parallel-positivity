// Exhaustive incidence completions of the two depth-two trees at an ordered
// edge in a cubic bipartite graph of girth 6, 14..22 vertices. This is NOT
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
// A point graph can have inequivalent decompositions into triples.
// Keep the third vertex for each adjacent pair, testing both orientations
// of the incidence matrix. Fingerprints only narrow the candidate list.
struct System{
    int h;
    U adj[11]={},third[11][11]={};
    System(int h,const U *rows):h(h){
        for(int i=0;i<h;i++){
            U s=rows[i];assert(popcount(s)==3);
            for(U a=s;a;a&=a-1){
                int v=first(a);assert(!(adj[v]&s));adj[v]|=s^bit(v);
                for(U b=s^bit(v);b;b&=b-1)third[v][first(b)]=s^bit(v)^bit(first(b));
            }
        }
    }
    using Opt=array<U,11>;
    [[gnu::noinline]] bool match(const System&b,U todo,U used,const Opt&can)const{
        if(!todo)return true;
        int x=-1,best=h+1;
        for(U a=todo;a;a&=a-1){
            int i=first(a),s=popcount(can[i]&~used);
            if(!s)return false;
            if(s<best)x=i,best=s;
        }
        U remaining=todo^bit(x),assigned=(bit(h)-1)^todo;
        for(U a=can[x]&~used;a;a&=a-1){
            int y=first(a);Opt next=can;next[x]=bit(y);bool ok=true;
            for(U t=remaining;t;t&=t-1){
                int z=first(t);
                next[z]&=(adj[x]&bit(z))?b.adj[y]:~b.adj[y];
                if(!next[z]){ok=false;break;}
            }
            if(!ok)continue;
            for(U t=assigned&adj[x];t;t&=t-1){
                int z=first(t),w=first(third[x][z]);
                next[w]&=b.third[y][first(can[z])];
                if(!next[w]){ok=false;break;}
            }
            if(ok&&match(b,remaining,used|bit(y),next))return true;
        }
        return false;
    }
    bool iso(const System&b)const{
        Opt a;a.fill(bit(h)-1);
        return match(b,bit(h)-1,0,a);
    }
};
struct Cages{
    int extra,h,n,t;
    U adj[18]={},rows[18]={};
    
    vector<array<unsigned short,256>> image;
    I mass=0,leaves=0,nodes=0,internal=0;
    I counts[13]={};
    map<Fingerprint,vector<int>> known;
    vector<pair<System,System>> examples;
    vector<I> bygroup;
    ofstream out;
    Cages(int x):extra(x),h(7+x),n(2*h),t(4+x),out("results/cages6_"+to_string(n)+".raw"){
        assert(x>=0&&x<=4&&out);
        // Y: four leaves, x extra vertices, two parents of X leaves, root.
        put(0,bit(t+2)|bit(t)|bit(t+1));
        for(int i=0;i<2;i++)put(i+1,bit(t+2)|bit(2*i)|bit(2*i+1));
        int p[8];iota(p,p+8,0);
        do{
            for(int g=0;g<8;g++){
                for(int u=0;u<4;u++){
                    int a=u/2,b=u%2;
                    p[u]=2*(a^(g&1))+(b^(g>>(1+a)&1));
                }
                image.emplace_back();auto&z=image.back();z[0]=0;
                for(U m=1;m<bit(t);m++)z[m]=z[m&(m-1)]|bit(p[first(m)]);
            }
        }while(next_permutation(p+4,p+t));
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
        U no=bit(a)|adj[a];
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
                I a=0;
                for(int j=0;j<h;j++)if(j!=i){
                    int c=popcount(S[i]&S[j]);a+=I(1)<<(4*c+28*int((S[i]>>j)&1));
                }
                assert(popcount(S[i])==6);f[side*h+i]=a;
            }
        }
        sort(f.begin(),f.begin()+n);
        auto &bucket=known[f];
        System current(h,rows);
        for(int id:bucket){
            const auto&[a,b]=examples[id];
            if(current.iso(a)||current.iso(b)){bygroup[id]+=mu;return;}
        }
        int id=int(examples.size());
        {
            U transpose[11]={};
            for(int i=0;i<h;i++)for(U u=rows[i];u;u&=u-1)transpose[first(u)]|=bit(i);
            examples.emplace_back(current,System(h,transpose));
            bucket.push_back(id);
            bygroup.push_back(0);
            out<<"GRAPH "<<id;
            for(int i=0;i<h;i++)out<<" "<<rows[i];
            out<<"\n";
        }
        bygroup[id]+=mu;
    }
    // Add one complete row. No new pair in the point graph may already
    // have distance 1, as this would produce a C4.
    [[gnu::noinline]] void dfs(int depth,const vector<int>&stab){
        ++nodes;++counts[depth];
        if(depth==t){emit(stab.size());return;}
        int base=depth<4?t+depth/2:-1;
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
            put(3+depth,choice|(base>=0?bit(base):0));++internal;
            dfs(depth+1,stab.size()==1?stab:next);
            undo(3+depth);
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
        cout<<"CAGES6 n="<<n<<" group="<<image.size()<<" mass="<<mass
           <<" leaf_orbits="<<leaves<<" nodes="<<nodes<<" invariants="<<known.size()<<" classes="<<examples.size()
           <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    for(int n=stoi(argv[1]);n<=stoi(argv[2]);n+=2){
        assert(n>=14&&n<=22&&!(n%2));Cages(n/2-7).run();
    }
}
