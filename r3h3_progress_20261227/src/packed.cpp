// Independent polynomial reader and GMP verifier. No shared counted DP,
// convolution, or archive decoding code. Input files are always read-only.
#include <gmp.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cinttypes>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using D=__uint128_t;
using P=vector<U>;
using Q=array<int,4>;
void require(bool cond, const char*s){if(!cond)throw runtime_error(s);}
string decimal(D x){
    string r;
    do{r.push_back(char(x%10)+'0');x/=10;}while(x);
    reverse(r.begin(),r.end());return r;
}
struct IO{
    FILE*f;
    explicit IO(const string&name):f(fopen(name.c_str(),"rb")){require(f,"open law");}
    ~IO(){fclose(f);}
    U le(int n){
        U x=0;
        for(int i=0;i<n;++i){int c=getc_unlocked(f);require(c>=0,"truncated header");x+=U(c)<<(8*i);}
        return x;
    }
    U number(){
        U x=0;
        for(int j=0;j<=49;j+=7){
            int c=getc_unlocked(f);require(c>=0,"truncated data");
            x+=U(c&127)<<j;
            if(c<128){require(!j||c,"noncanonical variable length integer");return x;}
        }
        throw runtime_error("data overflow");
    }
};
struct Zint{
    mpz_t x;
    Zint(){mpz_init(x);}
    ~Zint(){mpz_clear(x);}
    void load(const vector<D>&v){mpz_import(x,v.size(),-1,sizeof(D),0,0,v.data());}
};
struct Record{Q q;int mult;};
struct End{int L,T,K,B,next,br;};
struct Audit{
    const string name;
    bool symmetric=false;
    int n,m,H,stride,span;
    vector<pair<int,int>> edges;
    vector<Record> reps;
    vector<End> ends;
    vector<int> pairid;
    vector<P> marginal;
    vector<int> pos,addr;
    P total;
    vector<D> block,coef;
    Zint Z,A,B,J,F;
    U checked=0,paired=0,nonzero=0,weighted=0,consistent=0;
    D largest=0;
    int npair=0;
    int index(int x,int y) const{return min(x,y)*n+max(x,y);}
    Audit(string s):name(s){
        ifstream g("data/"+s+".in");g>>n>>m;require(g&&n>=14&&n<=36&&m*2==n*3,"graph order");
        H=m-n+1;stride=2*n-1;span=H*stride+n;
        set<int> E;
        for(int j=0;j<m;j++){
            int x,y;g>>x>>y;
            require(g&&x>=0&&y<n&&x<y&&E.insert(index(x,y)).second,"edge list");edges.push_back({x,y});
        }
        pairid.resize(n*n);iota(pairid.begin(),pairid.end(),0);
        ifstream au("data/"+s+".aut");vector<int> perm(n);
        int na=0;
        while(au>>perm[0]){
            for(int i=1;i<n;++i)au>>perm[i];
            require(au&&*min_element(perm.begin(),perm.end())==0&&*max_element(perm.begin(),perm.end())==n-1&&
                    int(set<int>(perm.begin(),perm.end()).size())==n,"not a permutation");
            for(auto [x,y]:edges)require(E.count(index(perm[x],perm[y])),"bad automorphism");
            for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                int a=index(i,j),b=index(perm[i],perm[j]);pairid[a]=min(pairid[a],b);
            }
            ++na;
        }
        require(na>0,"no automorphisms");
        marginal.resize(n*n);
        ifstream r("data/"+s+".reps"),l("results/"+s+".low"),h("results/"+s+".high2");
        Record w;
        while(r>>w.q[0]>>w.q[1]>>w.q[2]>>w.q[3]>>w.mult){
            reps.push_back(w);require(w.mult>0&&is_sorted(w.q.begin(),w.q.end())&&
                w.q[0]>=0&&w.q[3]<n&&adjacent_find(w.q.begin(),w.q.end())==w.q.end(),"bad representative");
            for(int j=1;j<=3;++j){
                Q q=w.q;swap(q[1],q[j]);End u;
                for(int v:q){int x,y;l>>x;h>>y;require(x==v&&y==v,"inconsistent terminals");}
                int e,d,sx,sy,sz,k,z;
                l>>e>>d>>u.L>>u.T>>sx>>sy>>sz;
                h>>k>>u.K>>u.B>>u.next>>z>>u.br;
                require(l&&h&&e==k&&k==w.mult&&u.L>0&&u.T>0&&u.K>0&&u.B>0,"bad end data");
                ends.push_back(u);
            }
        }
        require(!reps.empty(),"missing representatives");
    }
    void load(IO&f){
        total.resize(1280);vector<U> cardinal(m+1);
        for(int i=0;i<1280;i++){
            U z=f.le(8);if(!z)continue;
            int k=i%64,h=i/64,r=k-h;
            require(k<=m&&h<=H&&0<=r&&r<n&&z<=(U(1)<<m),"out of range in Z");
            pos.push_back(i);addr.push_back(stride*h+r);cardinal[k]+=z;total[i]=z;
        }
        U choose=1;
        for(int i=0;i<=m;i++){require(cardinal[i]==choose,"binomial sum");choose=choose*(m-i)/(i+1);}
        require(total[n-1]&&total[64*H+m]==1&&total[0]==1,"spanning count");
        block.resize(span);coef.resize(2*span);
        for(int i:pos)block[stride*(i/64)+i%64-i/64]=total[i];
        Z.load(block);
    }
    void seen(int id,const P&v){
        auto&t=marginal[pairid[id]];
        if(t.empty()){t=v;++npair;}
        else{require(t==v,"disagreeing pair marginal");++consistent;}
    }
    void derivative(){
        vector<D> sum(1280);
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)
            require(!marginal[pairid[index(i,j)]].empty(),"missing pair marginal");
        for(auto [x,y]:edges){
            auto&v=marginal[pairid[index(x,y)]];
            for(size_t j=0;j<pos.size();j++)sum[pos[j]]+=v[j];
        }
        for(int k=0;k<=m;k++)for(int h=0;h<=H+1;h++){
            auto get=[&](const auto&v,int a,int b)->D{
                return a<0||a>m||b<0||b>H?D(0):D(v[a+64*b]);
            };
            D lhs=(k+1)*get(total,k+1,h)+k*get(total,k,h-1)+get(sum,k,h);
            D rhs=m*get(total,k,h)+get(sum,k,h-1);
            require(lhs==rhs,"edge-deletion derivative identity");
        }
    }
    void one(IO&f,int id,int j){
        const auto&u=ends.at(3*id+j);
        auto rep=reps[id];swap(rep.q[1],rep.q[1+j]);
        auto [a,b,c,d]=rep.q;
        P x(pos.size()),y(pos.size()),both(pos.size());
        for(U&z:x)z=f.number();
        for(U&z:y)z=f.number();
        for(U&z:both)z=f.number();
        U two=0;
        for(size_t i=0;i<pos.size();i++){
            U s=x[i]+y[i]+both[i];require(s<=total[pos[i]],"joint class overflow");
            if(pos[i]==n-2)two=total[pos[i]]-s;
            x[i]+=both[i];y[i]+=both[i];
        }
        seen(index(a,b),x);seen(index(c,d),y);
        auto pack=[&](Zint&to,const P&v){
            for(size_t i=0;i<addr.size();i++)block[addr[i]]=v[i];
            to.load(block);
        };
        size_t count=0;
        if(!symmetric){
            pack(A,x);pack(B,y);pack(J,both);
            mpz_mul(F.x,J.x,Z.x);mpz_submul(F.x,A.x,B.x);
            require(mpz_sgn(F.x)>0,"negative or zero integer encoding");
            require(mpz_sizeinbase(F.x,2)<=128*coef.size(),"encoded range");
            mpz_export(coef.data(),&count,-1,sizeof(D),0,0,F.x);
            fill(coef.begin()+count,coef.end(),0);
        }else{
            // Alternate exact computation. Group unordered pairs of
            // (graphic rank, nullity) indices, reduce mod 2^128. The true
            // signed coefficients are in [-2^108,2^108]. A negative final
            // result is therefore always detected by the cap below.
            count=coef.size();fill(coef.begin(),coef.end(),0);
            for(size_t i=0;i<addr.size();i++){
                D *out=coef.data()+addr[i];
                const U l=x[i],r=y[i],p=both[i],s=total[pos[i]];
                out[addr[i]]+=D(p)*s-D(l)*r;
                for(size_t z=0;z<i;z++)
                    out[addr[z]]+=D(p)*total[pos[z]]+D(s)*both[z]-D(l)*y[z]-D(r)*x[z];
            }
        }
        U nz=0;D high=0,leading=0,next1=0,next2=0;D cap=D(1)<<(2*m);
        for(size_t i=0;i<count;++i){
            if(!coef[i])continue;
            D v=coef[i];int h=i/stride,k=i%stride+h;
            require(v<=cap,"negative coefficient or illegal carry");
            require(h<=2*H&&k>=u.L&&k<=2*m-u.K,"support");
            largest=max(largest,v);++nz;
            if(k==u.L){require(h==0,"leading q degree");leading=v;}
            if(k==2*m-u.K){require(h==2*H-u.K+1,"top q degree");high=v;}
            if(k==2*m-u.K-1){
                if(h==2*H-u.K)next1=v;
                else if(h==2*H-u.K+1)next2=v;
                else throw runtime_error("second q degree");
            }
        }
        require(leading==D(u.T)&&high==D(u.B)&&next1==D((2*m-u.K)*u.B+u.next-u.br)&&next2==D(u.br),"wrong leading coefficient");
        require(two&&coef[2*n-3]==D(two)*total[n-1]&&!coef[2*n-2],"two-forest term");
        nonzero+=nz;weighted+=nz*rep.mult;checked++;paired+=rep.mult;
    }
    void run(string path){
        clock_t start=clock();
        IO f(path);load(f);vector<int> complete(reps.size());
        for(size_t i=0;i<reps.size();i++){
            int id=f.le(4);require(id>=0&&size_t(id)<reps.size()&&!complete[id]++,"record order");
            for(int j=0;j<20;j++)f.le(1);
            for(int j=0;j<3;j++)one(f,id,j);
            if(i%2500==2499)cout<<"GMP_REPLAY "<<name<<" done="<<(i+1)<<"/"<<reps.size()<<" cpu="<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
        }
        require(getc_unlocked(f.f)==EOF&&feof(f.f),"trailing bytes");
        require(checked==3*reps.size()&&paired==U(n*(n-1)*(n-2)*(n-3)/8),"missing data");
        derivative();
        cout<<(symmetric?"SYMMETRIC_OK ":"GMP_OK ")<<name<<" records="<<checked<<" paired="<<paired
            <<" nonzero="<<nonzero<<" weighted="<<weighted<<" largest="<<decimal(largest)
            <<" pair_orbits="<<npair<<" exact_marginal_comparisons="<<consistent
            <<" derivative=ok cpu="<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    try{
        if(argc>=3&&string(argv[1])=="--symmetric"){
            for(int i=2;i<argc;i++){
                Audit a(argv[i]);a.symmetric=true;a.run("laws/"+string(argv[i])+".bin");
            }
        }else if(argc==4&&string(argv[1])=="--alternate"){
            Audit(argv[2]).run(argv[3]);
        }else for(int i=1;i<argc;++i)Audit(argv[i]).run("laws/"+string(argv[i])+".bin");
    }catch(const exception&e){cerr<<"GMP_REJECT "<<e.what()<<endl;return 3;}
}
