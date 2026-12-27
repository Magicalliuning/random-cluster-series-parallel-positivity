// Uniform unrooted forest on Gray. At z=q, divide every internal layer
// component sum by q^|V|. For the remaining nine boundary vertices we
// need a single coefficient [q^8] after dividing (q)_k by q.
// No evaluations at q=0 of a singular rational expression.
#define BOARD_ONLY
#include "gray.cpp"
#include <cstring>
#ifdef __AVX512F__
#include <immintrin.h>
#endif
using J=__int128_t;
string decJ(J v){
    if(v<0)return "-"+decJ(-v);
    string s;do{s.push_back('0'+v%10);v/=10;}while(v);
    reverse(s.begin(),s.end());return s;
}
constexpr int R=9;
struct S{
    uint32_t x[R];
    S&operator+=(const S&b){
        for(int i=0;i<R;i++)x[i]+=b.x[i];
        return *this;
    }
    int degree()const{
        for(int i=R-1;i>0;i--)if(x[i])return i;
        return 0;
    }
    int mass()const{
        int64_t s=0;for(auto j:x)s+=j;
        assert(s<=(1<<27));return int(s);
    }
};
struct P{
    int64_t x[R];
    P&operator+=(const P&b){
        for(int i=0;i<R;i++)x[i]+=b.x[i];
        return *this;
    }
};
inline P wideMul(const S&a,const S&b){
    P p{};
    for(int i=0;i<R;++i)if(a.x[i])for(int j=0;j<R-i;j++)p.x[i+j]+=int64_t(a.x[i])*b.x[j];
    return p;
}
inline P kerMul(const S&a,const P&b){
    P p{};
    for(int i=0;i<R;++i)if(a.x[i])for(int j=0;j<R-i;j++)p.x[i+j]+=int64_t(a.x[i])*b.x[j];
    return p;
}
inline J final(const P&a,const P&b){
    J s=0;for(int i=0;i<R;i++)s+=J(a.x[i])*b.x[R-1-i];return s;
}
struct Short{
    S v;int d;
    void init(const S&s){v=s;d=s.degree();}
    S times(const S&b)const{
        if(!d){
            if(v.x[0]==1)return b;
            S r;for(int i=0;i<R;i++)r.x[i]=v.x[0]*b.x[i];return r;
        }
        S r{};
#ifdef __AVX512F__
        __m512i x=_mm512_maskz_loadu_epi32(0x1ff,b.x);
        __m512i y=_mm512_mullo_epi32(x,_mm512_set1_epi32(v.x[0]));
        // All coefficients are nonnegative and bounded by 2^27. Lane i
        // represents exactly degree i. Limiting a product to these 9
        // degrees commutes with later multiplication by polynomials.
#define STEP(i) if(d>=i)y=_mm512_add_epi32(y,_mm512_mullo_epi32(_mm512_set1_epi32(v.x[i]),_mm512_maskz_alignr_epi32(0xffff,x,_mm512_setzero_si512(),16-i)));
        STEP(1) STEP(2) STEP(3) STEP(4) STEP(5) STEP(6) STEP(7) STEP(8)
#undef STEP
        _mm512_mask_storeu_epi32(r.x,0x1ff,y);
#else
        for(int i=0;i<=d;i++)for(int j=0;j<R-i;j++)r.x[i+j]+=v.x[i]*b.x[j];
#endif
        return r;
    }
};
template<class Scalar>struct VM{Scalar v[9];};
template<class Scalar>struct PM{Scalar a[81],c;};
struct TR{S v[9][9][9];S aux[3][9];};
struct TM{VM<P> v[3];};
struct Answer{J X[3],Y[3],XY[3];};
struct Forest{
    const Board&B;
    int k,k2;uint32_t bin[20][20]={};
    Short conn[N],term[N],w[N][9];
    S Z[N];int nz[N];
    P K[4],kerZ[4],Z2;
    int h[9][9][9][9],hs[81][81],hm[81][81],psi[81];
    VM<S> one[24];P tail[24][9];
    PM<S> A[24][24];
    PM<P> same[24][24],mix[24][24],paired[24][24],inter[15][15];
    J direct[24][24],across[15][15];
    vector<TM>T;
    vector<Answer> values;
    J total=0;J cancellation[9]={};
    Forest(const Board&b):B(b),T(b.lists.size()),values(b.reps.size()){
        for(int i=0;i<20;i++){
            bin[i][0]=1;for(int j=1;j<=i;j++)bin[i][j]=bin[i-1][j]+bin[i-1][j-1];
        }
        // Connected spanning polynomials c(s) of the induced board.
        for(int s:B.sets){
            int64_t raw[20]={};int r=popcount(unsigned(s))-1;
            for(int j=0;j<=B.deg[s];j++)raw[j]=bin[B.deg[s]][j];
            for(int a:B.rec[s])if(a!=s){
                int p=popcount(unsigned(a))-1,t=B.deg[s^a];
                for(int i=0;i<=conn[a].d;i++)
                    for(int j=0;j<=t;j++)raw[p+i+j]-=int64_t(conn[a].v.x[i])*bin[t][j];
            }
            S x{};
            for(int j=0;j<20;j++)if(raw[j]){
                assert(j>=r&&j-r<=4&&raw[j]>0);x.x[j-r]=raw[j];
            }
            conn[s].init(x);
        }
        // Check SIMD against scalar convolution before using the kernel.
        for(int i=0;i<R;i++){
            S a{},b{};for(int j=0;j<=i;j++)a.x[j]=2*j+1;
            for(int j=0;j<9;j++)b.x[j]=j*j+2;
            Short w;w.init(a);S r=w.times(b);P t=wideMul(a,b);
            for(int j=0;j<9;j++)assert(r.x[j]==t.x[j]);
        }
    }
    void kernels(int n){
        k=n;k2=k*k;
        for(int c=0;c<4;c++){
            P v{};
            if(c==0)v.x[0]=1;
            if(c==1)v.x[0]=-1;
            if(c==2)v.x[0]=2;
            if(c==3){v.x[0]=-6;v.x[1]=1;}
            for(int i=c+1;i<k;i++){
                for(int a=8;a>0;--a)v.x[a]=v.x[a-1]-i*v.x[a];
                v.x[0]*=-i;
            }
            K[c]=v;
        }
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            psi[i*k+j]=(i!=j);
            for(int l=0;l<k;l++)for(int r=0;r<k;r++){
                int a;
                if(i==j||l==r)a=i==j&&l==r?0:1;
                else a=3-((i==l)+(i==r)+(j==l)+(j==r));
                assert(a<k);
                h[i][j][l][r]=a;hs[i*k+j][l*k+r]=a;hm[i*k+l][j*k+r]=a;
            }
        }
    }
    void plane(const Part&p){
        for(int a:B.sets){
            int size[9]={};int mask=0;S z=conn[a].v;
            each(a&511,[&](int i){int u=p[i];++size[u];mask|=1<<u;});nz[a]=mask;
            each(mask,[&](int l){
                S v{};
                for(int j=1;j<=size[l];j++)v.x[j-1]=bin[size[l]][j];
                auto t=conn[a].times(v);w[a][l].init(t);z+=t;
            });
            term[a].init(z);
        }
        Z[0].x[0]=1;
        for(int a=1;a<N;a++){
            S z{};for(int c:B.rec[a])z+=term[c].times(Z[a^c]);Z[a]=z;
        }
        Z[ALL].mass();
        Z2=wideMul(Z[ALL],Z[ALL]);
        for(int c=0;c<4;c++)kerZ[c]=kerMul(Z[ALL],K[c]);
    }
    P combine(const S *v)const{
        P r{};for(int i=0;i<min(k,4);i++)r+=kerMul(v[i],K[i]);
        return r;
    }
    void pairs(const Part&p){
        fill_n(one,24,VM<S>{});for(auto&r:A)fill_n(r,24,PM<S>{});
        for(int u=0;u<9;u++)one[15+u].v[p[u]].x[0]=1;
        for(int s:B.sets){
            auto &z=Z[ALL^s];S e=conn[s].times(z);
            for(unsigned a=s;a;a&=a-1){
                int i=countr_zero(a);each(a&(a-1),[&](int j){A[i][j].c+=e;});
            }
            each(nz[s],[&](int l){
                S v=w[s][l].times(z);
                for(unsigned a=s;a;a&=a-1){
                    int i=countr_zero(a);one[i].v[l]+=v;
                    each(a&(a-1),[&](int j){A[i][j].a[l*k+l]+=v;});
                }
            });
        }
        for(int s:B.sets)if(nz[s]){
            S right[15][9]={};
            for(int t:B.mates[s]){
                auto&z=Z[ALL^s^t];
                each(nz[t],[&](int l){
                    S v=w[t][l].times(z);each(t,[&](int j){right[j][l]+=v;});
                });
            }
            for(int j=1;j<15;j++)if(!(s>>j&1)&&(s&((1<<j)-1))){
                unsigned left=s&((1<<j)-1);
                each(nz[s],[&](int l){
                    for(int h=0;h<k;h++){
                        S v=w[s][l].times(right[j][h]);
                        each(left,[&](int i){A[i][j].a[l*k+h]+=v;});
                    }
                });
            }
        }
        for(int i=0;i<24;i++)for(int l=0;l<k;l++)tail[i][l]=i<15?wideMul(one[i].v[l],Z[ALL]):(one[i].v[l].x[0]?Z2:P{});
        for(int i=0;i<24;i++)for(int j=i+1;j<24;j++){
            auto &t=A[i][j];
            if(j>=15){
                for(int l=0;l<k;l++)t.a[l*k+p[j-15]]=(i<15?one[i].v[l]:one[i].v[l].x[0]?Z[ALL]:S{});
            }
            // Even a pair of boundary marks is padded to occupy one layer.
            // The complementary two marks always take the two other layers.
            paired[i][j].c=paired[j][i].c=wideMul(t.c,Z[ALL]);
            for(int a=0;a<k2;a++){
                int b=a%k*k+a/k;
                paired[i][j].a[a]=paired[j][i].a[b]=wideMul(t.a[a],Z[ALL]);
                S os[4]={},om[4]={};
                os[psi[a]]+=t.c;
                for(int l=0;l<k2;l++){
                    os[hs[a][l]]+=t.a[l];om[hm[a][l]]+=t.a[l];
                }
                same[i][j].a[a]=same[j][i].a[a]=combine(os);
                mix[i][j].a[a]=mix[j][i].a[b]=combine(om);
            }
            same[i][j].c=same[j][i].c=same[i][j].a[0];
            direct[i][j]=direct[j][i]=final(same[i][j].c,Z2);
        }
        for(int i=0;i<15;i++)for(int j=0;j<15;j++){
            J x=0;
            for(int a=0;a<k;a++)for(int b=0;b<k;b++){
                auto v=wideMul(one[i].v[a],one[j].v[b]);
                inter[i][j].a[a*k+b]=v;x+=final(kerZ[a!=b],v);
            }
            across[i][j]=x;
        }
    }
    void triples(){
        for(size_t p=0;p<B.lists.size();p++){
            auto&r=B.lists[p];TR u{};
            for(int a:r.same)each(nz[a],[&](int i){u.v[i][i][i]+=w[a][i].times(Z[ALL^a]);});
            for(auto [a,b,l]:r.two){
                auto&z=Z[ALL^a^b];
                each(nz[b],[&](int j){
                    S v=w[b][j].times(z);u.aux[l][j]+=conn[a].times(v);
                    each(nz[a],[&](int i){u.v[l==0?j:i][l==1?j:i][l==2?j:i]+=w[a][i].times(v);});
                });
            }
            for(auto [a,b,c]:r.three){
                auto&z=Z[ALL^a^b^c];
                each(nz[a],[&](int i){
                    S x=w[a][i].times(z);
                    each(nz[b],[&](int j){
                        S y=w[b][j].times(x);
                        each(nz[c],[&](int l){u.v[i][j][l]+=w[c][l].times(y);});
                    });
                });
            }
            for(int a=0;a<3;a++)for(int l=0;l<k;l++){
                S m[4]={};
                for(int i=0;i<k;i++){
                    m[psi[i*k+l]]+=u.aux[a][i];
                    for(int j=0;j<k;j++)for(int b=0;b<k;b++){
                        const S&z=a==0?u.v[i][j][b]:a==1?u.v[j][i][b]:u.v[j][b][i];
                        m[h[j][b][i][l]]+=z;
                    }
                }
                T[p].v[a].v[l]=combine(m);
            }
        }
    }
    J pairmoment(Mark a,Mark b)const{
        if(a.plane==b.plane||a.plane==3||b.plane==3)return direct[a.v][b.v];
        return across[a.v][b.v];
    }
    void score(const Task&t,Answer&Z)const{
        auto&m=t.A;auto [a,b,c,d]=t.ord;
        int u=m[a].v,v=m[b].v,x=m[c].v,y=m[d].v;
        for(int j=0;j<3;j++){
            Z.X[j]+=pairmoment(m[0],m[1+j]);
            Z.Y[j]+=pairmoment(m[1+(j+1)%3],m[1+(j+2)%3]);
        }
        if(t.hard){
            auto &p=T[B.tid[u][v][x]];
            for(int j=0;j<3;j++){
                J s=0;for(int l=0;l<k;l++)s+=final(p.v[j].v[l],tail[y][l]);
                Z.XY[(t.ord[j]^d)-1]+=s;
            }
        }else{
            auto&Y=(m[c].plane==m[d].plane||x>=15||y>=15)?paired[x][y]:inter[x][y];
            auto&U=same[u][v],&V=mix[u][v],&W=mix[v][u];
            J i=final(U.c,Y.c),j=0,r=0;
            for(int h=0;h<k2;h++){
                i+=final(U.a[h],Y.a[h]);j+=final(V.a[h],Y.a[h]);r+=final(W.a[h],Y.a[h]);
            }
            Z.XY[(a^b)-1]+=i;Z.XY[(a^c)-1]+=j;Z.XY[(a^d)-1]+=r;
        }
    }
    void run(string path){
        int n=0,raw=0;
        for(auto&o:B.orbs){
            kernels(o.k);plane(o.p);pairs(o.p);triples();
            for(int i=0;i<9;i++)for(int j=0;j<=i;j++)
                cancellation[i]+=J(o.s.size())*kerZ[0].x[j]*Z2.x[i-j];
            total+=J(o.s.size())*final(kerZ[0],Z2);
            for(int perm:o.s){
                ++raw;auto&v=B.task[perm];
                for(size_t i=0;i<v.size();i++)score(v[i],values[i]);
            }
            ++n;
            if(n==1||n%20==0)cout<<"FOREST classes="<<n<<" raw="<<raw<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        assert(raw==21147&&total>0&&total==cancellation[8]);
        for(int i=0;i<8;i++)assert(cancellation[i]==0);
        ofstream out(path);assert(out);
        out<<"0 0 0 "<<decJ(total)<<"\n";
        for(int i=0;i<int(values.size());i++)for(int r=0;r<3;r++){
            auto&v=values[i];assert(v.XY[r]>0&&v.X[r]>=v.XY[r]&&v.Y[r]>=v.XY[r]);
            out<<i<<" "<<r<<" "<<decJ(v.X[r])<<" "<<decJ(v.Y[r])<<" "<<decJ(v.XY[r])<<"\n";
        }
        cout<<"DONE FOREST total="<<decJ(total)<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    static Board b;static Forest f(b);f.run(argv[1]);
}
