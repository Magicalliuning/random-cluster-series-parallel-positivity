// Fixed-point upper certificate. Same plan as nucleus.cpp. No floating-point state.
// Scale 2^96. The checks before each addition certify the absence of overflow.
// For x <= 2^104-1, a^j <= 2^21, so multiplying before division is safe.
#include "graph.hpp"
#include <immintrin.h>
#include <memory>
#include <ctime>
using U=uint32_t;
using W=__uint128_t;
constexpr W one=W(1)<<96,capweight=W(1)<<104;
string show(W x){
    string s;do{s.push_back(char('0'+x%10));x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
struct Scale{U p;int e;};
struct V{
    W a[5];
    V add(const V& b)const{
        V v;W check=0;
        for(int j=0;j<5;j++){v.a[j]=a[j]+b.a[j];check|=v.a[j];}
        assert(check<capweight);return v;
    }
    V times(Scale m)const{
        if(!m.e)return *this;
        V v;W bias=(W(1)<<m.e)-1;
        for(int j=0;j<5;j++)v.a[j]=(a[j]*m.p+bias)>>m.e;
        return v;
    }
    V up(int sh)const{if(!sh)return *this;return V{{0,a[0],a[1],a[2],a[3]}};}
};
static_assert(sizeof(V)==80);
struct Layer{
    int in=0,out=0,carry=0,n0=0,n1=0,step=0;
    U mask=0,fin=0,fout=0,before=0,s[8]={};
    void run(const V*old,V*next,U assignment,const Scale*P)const{
        int f=popcount(assignment&(fin|fout)),power=popcount(assignment&fout);
        int par=popcount(assignment&before)&1;
        U n=1u<<carry;
        // put outgoing edges in the most significant free positions.
        if(in==1&&out==2){
            assert(!f&&!power);
            for(U x=0;x<n;x++){
                auto h=_pdep_u32(x,mask);int b=(__builtin_parity(x)^par)^1;
                V A=old[h],B=old[h|s[1]],C=B.times(P[1]);
                next[x]=A;next[x+n]=C;next[x+2*n]=C;
                next[x+3*n]=A.add(B.up(b)).times(P[2]);
            }
        }else if(in==2&&out==1){
            assert(!f&&!power);
            for(U x=0;x<n;x++){
                auto h=_pdep_u32(x,mask);int b=__builtin_parity(x)^par;
                V A=old[h],B=old[h|s[1]],C=old[h|s[2]],D=old[h|s[3]];
                next[x]=A.add(D);
                next[x+n]=B.add(C).add(D.up(b)).times(P[1]);
            }
        }else{
            for(U j=0;j<(1u<<out);j++){
                int d=f+popcount(j);
                Scale scale=P[power+popcount(j)];
                U keys[8],len=0;
                int tr=-1;
                for(U i=0;i<(1u<<in);i++){
                    int z=d+popcount(i);
                    if(z==0||z==2)keys[len++]=s[i];
                    if(z==3)tr=i;
                }
                for(U x=0;x<n;x++){
                    U h=_pdep_u32(x,mask);V A{};
                    for(U i=0;i<len;i++)A=A.add(old[h|keys[i]]);
                    if(tr>=0)A=A.add(old[h|s[tr]].up(__builtin_parity(x)^par^__builtin_parity(unsigned(tr))));
                    next[x+n*j]=A.times(scale);
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    string name=argv[1];Graph g(name);int n=g.n,m=g.m;
    int numer=stoi(argv[3]),cap=stoi(argv[4]);assert(2<=numer&&numer<=100&&cap>=5&&cap<=24);
    vector<int> order(n),at(n,-1);
    ifstream inp(argv[2]);
    for(int i=0;i<n;i++){int v;assert(inp>>v);assert(0<=v&&v<n&&at[v]==-1);order[i]=v;at[v]=i;}
    int extra;assert(!(inp>>extra));
    vector<int> lo(m),hi(m),w(n),frozen(m,-1),freeze;
    vector<vector<int>> edges(n);
    for(int i=0;i<m;i++){
        auto [a,b]=g.e[i];int l=at[a],h=at[b];if(l>h)swap(l,h);
        lo[i]=l;hi[i]=h;edges[l].push_back(i);edges[h].push_back(i);
        for(int j=l;j<h;j++)w[j]++;
    }
    int full=*max_element(w.begin(),w.end());
    while(*max_element(w.begin(),w.end())>cap){
        int best=-1;long long bestcost=-1;
        for(int i=0;i<m;i++)if(frozen[i]<0){
            long long cost=0;
            for(int j=lo[i];j<hi[i];j++)cost+=(1ll<<w[j])+(w[j]>cap?1ll<<38:0);
            if(cost>bestcost)bestcost=cost,best=i;
        }
        assert(best>=0&&freeze.size()<8);
        frozen[best]=freeze.size();freeze.push_back(best);
        for(int j=lo[best];j<hi[best];j++)w[j]--;
    }
    int peak=*max_element(w.begin(),w.end());
    unsigned batches=1u<<freeze.size();
    long long work=0;
    for(int a:w)work+=1ll<<a;
    cout<<"NUCLEUS_PLAN "<<name<<" cutwidth="<<full<<" active="<<peak<<" slices="<<batches<<" work="<<batches*work<<endl;
    assert(peak<=24&&work*batches<10000000000LL);
    vector<Layer> plan(n);vector<int> live;
    U active=0;
    for(int j=0;j<n;j++){
        auto& a=plan[j];a.step=j;a.n0=live.size();a.before=active;
        vector<int> cont;
        for(int i=0;i<a.n0;i++){
            int e=live[i];assert(lo[e]<j&&hi[e]>=j);
            if(hi[e]!=j)a.mask|=1u<<i,cont.push_back(e);
        }
        a.in=a.n0-cont.size();a.carry=cont.size();
        for(int i=0;i<(1<<a.in);i++)a.s[i]=_pdep_u32(i,~a.mask);
        for(int e:edges[j]){
            if(frozen[e]>=0){
                auto b=1u<<frozen[e];
                (lo[e]==j?a.fout:a.fin)|=b;active^=b;
            }else if(lo[e]==j)cont.push_back(e),++a.out;
        }
        live=cont;a.n1=live.size();
        assert(a.in+a.out+popcount(a.fin|a.fout)==3&&a.n1==w[j]);
    }
    assert(live.empty()&&!active);
    U a=numer;
    Scale P[4]={{1,0},{a,8},{a*a,16},{a*a*a,24}};
    unique_ptr<V[]> A(new V[1u<<peak]),B(new V[1u<<peak]);
    V total{};
    string path="results/"+name+".fixed"+to_string(numer);
    assert(!ifstream(path));
    ofstream out(path);assert(out);
    out<<name<<" "<<n<<" "<<numer<<" 96 "<<full<<" "<<peak<<" "<<batches<<"\n";
    for(int i:order)out<<i<<" ";
    out<<"\n";for(int i:freeze)out<<i<<" ";out<<"\n";
    for(U f=0;f<batches;f++){
        V *x=A.get(),*y=B.get();x[0]=V{{one,0,0,0,0}};
        for(auto&o:plan){o.run(x,y,f,P);swap(x,y);}
        total=total.add(x[0]);
        out<<f;for(W y0:x[0].a)out<<" "<<show(y0);out<<endl;
        cout<<"FIXED_SLICE "<<name<<" "<<(f+1)<<"/"<<batches<<" cpu_ms="<<1000*clock()/CLOCKS_PER_SEC<<endl;
    }
    out<<"sum";for(W v:total.a)out<<" "<<show(v);out<<endl;
    assert(out&&total.a[4]>0);
    cout<<"FIXED_OK "<<name<<" numer="<<numer<<" rank5_2p96="<<show(total.a[4])<<" cpu_ms="<<1000*clock()/CLOCKS_PER_SEC<<endl;
}
