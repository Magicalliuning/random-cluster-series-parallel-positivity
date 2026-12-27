// Four marked points at arbitrary positions on a Heawood network.
// Uniform unmarked edges, separate variables on every marked edge segment.
// Exact integer checks on the entire polynomial, no sampling.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
namespace {
constexpr int N=14,M=21,H=8,NP=(M+1)*(H+1),ND=(2*M+1)*(2*H+1);
using I=int64_t;
using Byte=uint8_t;
using Quad=array<int,4>;
using Edge=pair<int,int>;
using Poly=array<int,NP>;
using Law=array<Poly,10>; // Z, three copies of (X,Y,XY)
using Product=array<I,ND>;
using Three=array<Product,3>;
using Perm=array<int,N+M>;
struct DSU{
    array<Byte,18> a;
    DSU(){iota(a.begin(),a.end(),0);}
    bool join(int i,int j){
        Byte x=a[i],y=a[j];if(x==y)return false;
        if(x>y)swap(x,y);
        for(auto&v:a)if(v==y)v=x;
        return true;
    }
};
struct State{DSU d;Byte size,cycles;};
Edge E[M];
vector<State> table;
vector<Perm> group;
struct Pattern{Quad q;int mult;};
vector<Pattern> orbit;
I labelled[5][5]={},representatives[5][5]={};
void graph(){
    ifstream f("data/Heawood.in");int v,m;f>>v>>m;assert(v==N&&m==M);
    for(auto&[a,b]:E){f>>a>>b;assert(f&&0<=a&&a<b&&b<N);}
    ifstream aut("data/Heawood.aut");Perm p;
    while(aut>>p[0]){
        for(int i=1;i<N;i++)aut>>p[i];
        assert(aut&&set<int>(p.begin(),p.begin()+N).size()==N&&
               *min_element(p.begin(),p.begin()+N)==0&&*max_element(p.begin(),p.begin()+N)==N-1);
        for(int i=0;i<M;i++){
            auto [a,b]=E[i];auto [u,v0]=minmax(p[a],p[b]);int z=find(E,E+M,Edge{u,v0})-E;
            assert(z<M);p[i+N]=z+N;
        }
        group.push_back(p);
    }
    assert(group.size()==336&&set<Perm>(group.begin(),group.end()).size()==336);
    set<Quad> all,covered;
    for(int i=0;i<N+M;i++)for(int j=i+(i<N);j<N+M;j++)
    for(int k=j+(j<N);k<N+M;k++)for(int l=k+(k<N);l<N+M;l++){
        Quad q={i,j,k,l};all.insert(q);
        int a=0;set<int> z;for(int t:q)if(t>=N)++a,z.insert(t);
        ++labelled[a][z.size()];
        if(covered.count(q))continue;
        set<Quad> eq;
        for(auto &p:group){
            Quad w;for(int t=0;t<4;t++)w[t]=p[q[t]];
            sort(w.begin(),w.end());eq.insert(w);
        }
        assert(eq.count(q)&&group.size()%eq.size()==0);
        for(auto &w:eq)assert(covered.insert(w).second);
        orbit.push_back({q,int(eq.size())});++representatives[a][z.size()];
    }
    assert(all==covered);
    cout<<"PLACEMENTS n="<<N<<" m="<<M<<" labelled="<<all.size()<<" orbits="<<orbit.size()<<endl;
    for(int i=0;i<=4;i++)for(int j=0;j<=4;j++)if(labelled[i][j])
        cout<<"LAYOUT interior="<<i<<" split_edges="<<j<<" labelled="<<labelled[i][j]<<" representatives="<<representatives[i][j]<<endl;
}
void make_table(){
    table.resize(1<<M);table[0].size=table[0].cycles=0;
    for(unsigned i=1;i<table.size();i++){
        auto&v=table[i];v=table[i&(i-1)];
        auto [a,b]=E[countr_zero(i)];
        ++v.size;v.cycles+=!v.d.join(a,b);
        assert(v.cycles<=H);
    }
}
struct Route{int bits;Quad marks;};
struct Placement{
    Pattern p;
    int r=0,k=0,mask=0,n=N;
    vector<Edge> pieces;
    vector<int> macro,submask;
    vector<Route> ways[16];
    Quad marks;
    vector<Law> F;
    explicit Placement(Pattern x):p(x){
        int i=0;
        while(i<4&&p.q[i]<N){marks[i]=p.q[i];++i;}
        while(i<4){
            int e=p.q[i]-N;auto [a,b]=E[e];
            int bits=0;
            while(i<4&&p.q[i]==N+e){
                marks[i++]=n;
                pieces.push_back({a,n});a=n++;bits|=1<<r++;
            }
            pieces.push_back({a,b});bits|=1<<r++;
            mask|=1<<e;macro.push_back(e);submask.push_back(bits);++k;
        }
        assert(r<=8&&k<=4);
        F.resize(1<<r);
        for(int w=0;w<(1<<r);w++){
            int c=0;for(int j=0;j<k;j++)if((w&submask[j])==submask[j])c|=1<<j;
            DSU d;
            for(int i=0;i<r;i++)if(w>>i&1)d.join(pieces[i].first,pieces[i].second);
            Quad q=marks;for(int &a:q)a=d.a[a];
            ways[c].push_back({w,q});
        }
    }
    void project(){
        for(int w=0;w<1<<M;w++){
            const State &a=table[w];int c=0;
            for(int i=0;i<k;i++)c|=((w>>macro[i])&1)<<i;
            int h=a.size-popcount(unsigned(w&mask))+(M+1)*a.cycles;
            for(auto &u:ways[c]){
                auto &y=F[u.bits];++y[0][h];
                auto &v=a.d.a;
                int i=v[u.marks[0]],j=v[u.marks[1]],l=v[u.marks[2]],s=v[u.marks[3]];
                int A=i==j,B=l==s,C=i==l,D=j==s,U=i==s,V=j==l;
                y[1][h]+=A;y[2][h]+=B;y[3][h]+=A&B;
                y[4][h]+=C;y[5][h]+=D;y[6][h]+=C&D;
                y[7][h]+=U;y[8][h]+=V;y[9][h]+=U&V;
            }
        }
        for(auto&w:F)assert(accumulate(w[0].begin(),w[0].end(),0)==(1<<(M-k)));
    }
    struct Thin{
        int len=0;
        int expo[NP]={},w[NP]={};
        void set(const Poly&x){
            len=0;
            for(int i=0;i<NP;i++)if(x[i]){
                expo[len]=i%(M+1)+(2*M+1)*(i/(M+1));w[len++]=x[i];
            }
        }
    };
    static void product(Product&z,const Thin &a,const Thin&b,int sign){
        for(int i=0;i<a.len;i++){
            I val=I(sign)*a.w[i];I* start=z.data()+a.expo[i];
            for(int j=0;j<b.len;j++)start[b.expo[j]]+=val*b.w[j];
        }
    }
    int ternary=0;
    vector<Three> D;
    void multiply(){
        ternary=1;for(int i=0;i<r;i++)ternary*=3;
        D.resize(ternary);Thin row[10];
        for(int i=0;i<ternary;i++){
            int wi=0,both=0,t=i;
            for(int j=0;j<r;j++,t/=3){
                if(t%3==2)wi|=1<<j;
                if(t%3==1)both|=1<<j;
            }
            Law curr=F[wi];
            for(int u=both;u;u=(u-1)&both){
                const auto &w=F[wi|u];
                for(int a=0;a<10;a++)for(int b=0;b<NP;b++)curr[a][b]+=w[a][b];
            }
            for(int j=0;j<10;j++)row[j].set(curr[j]);
            for(int j=0;j<3;j++){
                auto &z=D[i][j];
                product(z,row[0],row[3*j+3],1);
                product(z,row[3*j+1],row[3*j+2],-1);
            }
        }
        for(int h=1;h<ternary;h*=3)for(int i=0;i<ternary;i+=3*h)for(int j=i;j<i+h;j++)
            for(int p=0;p<3;p++)for(int ix=0;ix<ND;ix++)
                D[j+h][p][ix]-=D[j][p][ix]+D[j+2*h][p][ix];
    }
    using Big=__int128_t;
    static string str(Big v){
        assert(v>=0);string s;
        do{s+='0'+v%10;v/=10;}while(v);reverse(s.begin(),s.end());return s;
    }
    template<class V>static Big ipow(V b,int p){
        Big x=1;while(p-->0)x*=b;return x;
    }
    // Independent evaluation after coefficient interpolation. The q
    // denominator is cleared to degree H for each partition function.
    void test(int id,int probe,ofstream&out)const{
        int qn=probe!=0,qd=1<<probe,t=probe==1?2:1;
        int a[8]={};
        for(int i=0;i<r;i++)a[i]=!probe?1:1+(i+probe-1)%3;
        Big flat[10]={},signedPoly[3]={},W[ND],Wone[NP];
        for(int i=0;i<ND;i++){
            int h=i/(2*M+1),u=i%(2*M+1);
            if(u>2*(M-k))W[i]=0;
            else W[i]=ipow(qn,h)*ipow(qd,2*H-h)*ipow(t,u);
        }
        for(int i=0;i<NP;i++){
            int h=i/(M+1),u=i%(M+1);
            Wone[i]=ipow(qn,h)*ipow(qd,H-h)*ipow(t,u);
        }
        for(int i=0;i<(1<<r);i++){
            Big mul=1;for(int j=0;j<r;j++)if(i>>j&1)mul*=a[j];
            for(int j=0;j<10;j++){
                Big b=0;for(int v=0;v<NP;v++)b+=F[i][j][v]*Wone[v];
                flat[j]+=b*mul;
            }
        }
        for(int i=0;i<ternary;i++){
            Big mul=1;int u=i;
            for(int j=0;j<r;j++,u/=3)mul*=ipow(a[j],u%3);
            for(int j=0;j<3;j++){
                Big b=0;for(int v=0;v<ND;v++)if(D[i][j][v])b+=D[i][j][v]*W[v];
                signedPoly[j]+=b*mul;
            }
        }
        out<<id<<" "<<probe;
        for(int j=0;j<10;j++)out<<" "<<str(flat[j]);
        for(int j=0;j<3;j++){
            Big check=flat[0]*flat[3*j+3]-flat[3*j+1]*flat[3*j+2];
            if(check<0){cerr<<"ALERT Heawood subdivision "<<id<<" "<<probe<<" "<<j<<endl;exit(42);}
            assert(check==signedPoly[j]&&check>0);out<<" "<<str(check);
        }
        out<<"\n";
    }
    struct Stat{I nonzero=0,negative=0,largest=0,bad=0;};
    Stat check(int id,ofstream&log,ofstream&negative,ofstream&probe){
        Stat s;I nz[3]={},ne[3]={},bad[3]={};
        for(int i=0;i<ternary;i++)for(int j=0;j<3;j++){
            for(int l=0;l<=2*M;l++){
                bool flag=false;I w[2*H+1];
                for(int h=0;h<=2*H;h++){
                    I a=D[i][j][h*(2*M+1)+l];w[h]=a;
                    if(!a)continue;
                    assert(l<=2*(M-k)&&abs(a)<=(I(1)<<50));
                    ++s.nonzero;++nz[j];s.largest=max(s.largest,a);
                    if(a<0)++s.negative,++ne[j],flag=true;
                }
                if(!flag)continue;
                negative<<id<<" "<<j<<" "<<i<<" "<<l;
                for(auto v:w)negative<<" "<<v;
                // The transformed coefficients are used ONLY if raw signs fail.
                Big z[2*H+1];copy(w,w+2*H+1,z);
                for(int a=1;a<=2*H;a++)for(int b=a;b>=1;b--)z[b]+=z[b-1];
                bool failed=*min_element(z,z+2*H+1)<0;negative<<" "<<failed<<"\n";
                if(failed)++s.bad,++bad[j];
            }
        }
        log<<id;
        for(int x:p.q)log<<" "<<x;
        log<<" "<<p.mult<<" "<<n<<" "<<k<<" "<<r<<" "<<ternary;
        for(int j=0;j<3;j++){
            assert(nz[j]);log<<" "<<nz[j]<<" "<<ne[j]<<" "<<bad[j];
        }
        log<<" "<<s.largest<<"\n";
        for(int i=0;i<3;i++)test(id,i,probe);
        return s;
    }
};
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    graph();
    int first=stoi(argv[1]),last=min(int(orbit.size()),stoi(argv[2]));
    if(first>=last)return 0;
    make_table();
    string base=argv[3];
    ofstream log(base+".tsv"),negative(base+".neg"),probe(base+".probes");
    assert(log&&negative&&probe);
    log<<"id a b c d mult n k r ternary nz0 neg0 bad0 nz1 neg1 bad1 nz2 neg2 bad2 largest\n";
    I nz=0,neg=0,bad=0,best=0,paired=0,weighted=0,sets=0;
    for(int i=first;i<last;i++){
        Placement A(orbit[i]);A.project();A.multiply();auto z=A.check(i,log,negative,probe);
        nz+=z.nonzero;neg+=z.negative;bad+=z.bad;best=max(best,z.largest);
        paired+=3*A.p.mult;weighted+=z.nonzero*A.p.mult;sets+=3*A.ternary;
        if((i-first)%10==0||i+1==last){
            log.flush();negative.flush();probe.flush();assert(log&&negative&&probe);
            cout<<"SUBDIVIDE done="<<(i+1)<<"/"<<last<<" segments="<<A.r<<" paired="<<paired<<" supports="<<sets
                <<" nz="<<nz<<" weighted="<<weighted<<" neg="<<neg<<" bad="<<bad<<" max="<<best
                <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    cout<<"END-SUBDIVIDE start="<<first<<" end="<<last<<" total="<<orbit.size()<<" bad="<<bad<<endl;
}
