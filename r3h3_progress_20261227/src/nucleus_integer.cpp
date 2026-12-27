// Independent integer upper certificate for the degree-(0,2,3) enumerator.
// Use the reverse elimination order, count all trivalent degrees 0..8,
// and charge each retained edge when its second endpoint is processed.
// Code h:M represents M * 256^(h-128). No floating-point state update.
#include "graph.hpp"
#include <immintrin.h>
#include <ctime>
using W=uint32_t;
using U=uint64_t;
constexpr W mask=(1u<<24)-1,one=(126u<<24)|(1u<<16);
inline W add(W x,W y){
    if(!x)return y;
    if(!y)return x;
    if(x<y)swap(x,y);
    W a=x>>24,b=y>>24;
    W v=(x&mask)+(a-b>=3?1:(((y&mask)-1)>>(8*(a-b)))+1);
    if(v>mask){v=(v+255)>>8;++a;}
    assert(a<255&&v>0&&v<=mask);
    return (a<<24)|v;
}
inline W mult(W x,W u,unsigned e){
    if(!x||!e)return x;
    W a=(x>>24)-e;
    U m=U(x&mask)*u;
    unsigned s=m<=mask?0:(m<=(U(mask)<<8)?8:(m<=(U(mask)<<16)?16:24));
    W v=W(((m-1)>>s)+1);
    a+=s/8;assert(v>=65536&&v<=mask&&a>=1&&a<255);
    return (a<<24)|v;
}
struct A{W w[9];};
template<int i,int j>inline void linear(const A*p,A&q,W m,int e){
    for(int h=0;h<=8;h++){
        W val=0;
        if constexpr(i>=1)val=p[0].w[h];
        if constexpr(i>=2)val=add(val,p[1].w[h]);
        if constexpr(i>=3)val=add(val,p[2].w[h]);
        if constexpr(i>=4)val=add(val,p[3].w[h]);
        if constexpr(j==1)if(h)val=add(val,p[i].w[h-1]);
        q.w[h]=mult(val,m,e);
    }
}
struct Op{
    int back=0,forward=0,b=0,c=0;
    W maskold=0,masknew=0,old[8]={},next[8]={},fleft=0,fright=0;
    void run(W f,const A*X,A*Y,W *z)const{
        W oldf=popcount(f&fleft),d=oldf+popcount(f&fright);
        int l=1<<c;
        // Avoid re-shuffling a large array: both frontiers are in global edge ID order.
        if(back==1&&forward==2){
            assert(!d);
            for(int u=0;u<l;u++){
                W j=_pdep_u32(u,maskold),k=_pdep_u32(u,masknew);
                const A& a=X[j];const A& b0=X[j|old[1]];
                A b1;
                linear<1,0>(&b0,b1,z[1],1);
                Y[k]=a;Y[k|next[1]]=b1;Y[k|next[2]]=b1;
                A&r=Y[k|next[3]];
                r.w[0]=a.w[0];
                for(int h=1;h<=8;h++)r.w[h]=add(a.w[h],b1.w[h-1]);
            }
        }else if(back==2&&forward==1){
            assert(!d);
            for(int u=0;u<l;u++){
                W j=_pdep_u32(u,maskold),k=_pdep_u32(u,masknew);
                const A&a=X[j];const A&x=X[j|old[1]];const A&y=X[j|old[2]];const A&b0=X[j|old[3]];
                A&r=Y[k];A&s=Y[k|next[1]];W last=0;
                for(int h=0;h<=8;h++){
                    W v=mult(b0.w[h],z[2],2);
                    r.w[h]=add(a.w[h],v);
                    s.w[h]=add(mult(add(x.w[h],y.w[h]),z[1],1),last);last=v;
                }
            }
        }else{
            for(int j=0;j<(1<<forward);j++){
                int q[8],e[8],sh[8],num=0;
                for(int i=0;i<(1<<back);i++){
                    int c0=__builtin_popcount(i),deg=d+c0+__builtin_popcount(j);
                    if(deg==1)continue;
                    assert(0<=deg&&deg<=3);
                    q[num]=old[i];e[num]=c0+oldf;sh[num]=(deg==3);num++;
                }
                for(int u=0;u<l;u++){
                    W m=_pdep_u32(u,maskold),k=_pdep_u32(u,masknew)|next[j];
                    A y{};
                    for(int i=0;i<num;i++){
                        auto&x=X[m|q[i]];
                        for(int h=sh[i];h<=8;h++)
                            y.w[h]=add(y.w[h],mult(x.w[h-sh[i]],z[e[i]],e[i]));
                    }
                    Y[k]=y;
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    string name=argv[1];Graph g(name);
    int n=g.n,m=g.m,pt=stoi(argv[2]);assert(10<=pt&&pt<=128);
    ifstream inp("results/"+name+".nuc10");
    string nm;int n0,den,ph,w,peak,batches;
    assert(inp>>nm>>n0>>den>>ph>>w>>peak>>batches);
    assert(nm==name&&n0==n&&den==10&&peak<=24&&has_single_bit(unsigned(batches)));
    vector<int> v(n),at(n,-1),frozen(m,-1);
    for(int i=n-1;i>=0;i--){
        assert(inp>>v[i]);assert(v[i]>=0&&v[i]<n&&at[v[i]]<0);at[v[i]]=i;
    }
    int nf=0;
    while(1<<nf<batches){int j;assert(inp>>j);assert(j>=0&&j<m&&frozen[j]<0);frozen[j]=nf++;}
    vector<Op> ops(n);
    int maxw=0;
    for(int i=0;i<n;i++){
        auto& p=ops[i];int h=0,k=0;
        for(int j=0;j<m;j++){
            auto [a,b]=g.e[j];int l=min(at[a],at[b]),r=max(at[a],at[b]);
            if(frozen[j]>=0){
                if(l==i)p.fright|=1u<<frozen[j];
                if(r==i)p.fleft|=1u<<frozen[j];
                continue;
            }
            if(l<i&&i<=r){
                if(i<r)p.maskold|=1u<<h;
                h++;
            }
            if(l<=i&&i<r){
                if(l<i)p.masknew|=1u<<k;
                k++;
            }
        }
        p.c=popcount(p.maskold);assert(p.c==popcount(p.masknew));
        p.back=h-p.c;p.forward=k-p.c;
        maxw=max(maxw,k);assert(h<=peak&&k<=peak);
        assert(p.back+p.forward+popcount(p.fleft|p.fright)==3);
        for(int j=0;j<(1<<p.back);j++)p.old[j]=_pdep_u32(j,~p.maskold);
        for(int j=0;j<(1<<p.forward);j++)p.next[j]=_pdep_u32(j,~p.masknew);
    }
    assert(maxw==peak);
    A *x=new A[1u<<peak],*y=new A[1u<<peak];
    W u=pt,z[]={1,u,u*u,u*u*u};
    ofstream out("results/"+name+".inuc"+to_string(pt));assert(out);
    out<<name<<" "<<pt<<" "<<peak<<" "<<batches<<endl;
    A total{};
    for(int j=0;j<batches;j++){
        x[0]=A{};x[0].w[0]=one;
        for(const auto&op:ops){op.run(j,x,y,z);swap(x,y);}
        out<<j;
        for(int h=0;h<=8;h++){
            auto val=x[0].w[h];
            assert(h%2==0||!val);
            total.w[h]=add(total.w[h],val);
            out<<" "<<val;
        }
        out<<endl;
        cout<<"NUCLEUS_INTEGER "<<name<<" dyadic="<<pt<<"/256 slice="<<j+1<<"/"<<batches<<" cpu_ms="<<clock()*1000/CLOCKS_PER_SEC<<endl;
    }
    assert(total.w[8]!=0);
    out<<"sum";for(auto v0:total.w)out<<" "<<v0;out<<endl;
    assert(out);delete[]x;delete[]y;
}
