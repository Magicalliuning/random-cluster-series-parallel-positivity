// Powers of two are needed only for the residue ring. q=numer/Q, z=p/b,
// b^2 | Q. Positive layer sums use unsigned 128-bit integers.
#define BOARD_ONLY
#include "gray.cpp"
using Signed=__int128_t;
struct Wide {
    L low,high;
    constexpr Wide(L a=0):low(a),high(0){}
    constexpr Wide(L a,L b):low(a),high(b){}
    static Wide from_signed(Signed a){return Wide(L(a),a<0?~L(0):0);}
    Wide& operator+=(const Wide &y){
        L l=y.low,h=y.high;
        low+=l;high+=h+(low<l);return *this;
    }
    friend Wide operator*(const Wide&x,L y){
        L a=L(W(x.low))*W(y);
        L b=(x.low>>64)*W(y)+(a>>64);
        L c=W(x.low)*(y>>64)+W(b);
        return Wide(W(a)|(c<<64),(x.low>>64)*(y>>64)+(b>>64)+(c>>64)+x.high*y);
    }
    friend Wide operator*(L x,const Wide&y){return y*x;}
    friend Wide operator*(const Wide&x,const Wide&y){
        Wide z=x*y.low;z.high+=x.low*y.high;return z;
    }
};
string decimal(Wide n){
    W a[]={W(n.low),W(n.low>>64),W(n.high),W(n.high>>64)};
    string out;
    do{
        L v=0;
        for(int i=3;i>=0;i--){v=(v<<64)|a[i];a[i]=W(v/10);v%=10;}
        out.push_back(char('0'+v));
    }while(a[0]||a[1]||a[2]||a[3]);
    reverse(out.begin(),out.end());return out;
}
void test_products(){
    W x=0x2d358dccaa6c78a5ULL;
    auto draw=[&](){x^=x<<13;x^=x>>7;x^=x<<17;return x;};
    auto gen=[&](){L a=draw(),b=draw();return (a<<64)|b;};
    for(int i=0;i<200;i++){
        Wide a(gen(),gen()),b(gen(),gen()),c=a;c+=b;
        cout<<decimal(a)<<" "<<decimal(b)<<" "<<decimal(c)<<" "<<decimal(a*b)<<" "<<decimal(a*b.low)<<"\n";
    }
}
template<class T>struct Vector{T v[9];};
template<class T>struct Matrix{T a[81],c;};
struct Tensor{L a[9][9][9];L b[3][9];};
struct Sum{Wide X[3],Y[3],XY[3];};
struct Triple{Vector<Wide> r[3];};
struct BigPlane{
    const Board&B;
    int beta,Q,k,k2,numer=1,zn;
    L conn[N],empty[N],Z[N],weight[N],attach[10],power[19];
    int nonzero[N];
    Vector<L> w[N],one[24];
    Matrix<L>P[24][24];
    Matrix<Wide>S[24][24],D[24][24],outer[15][15];
    Wide K[9][9][9][9],A[81][81],M[81][81],psi[81],factor;
    Wide total=0,unmarked[4],direct[24][24],inter[15][15];
    vector<Triple> T;
    vector<Sum> values;
    static L ipow(L x,int v){assert(v>=0&&v<=30);L r=1;while(v--)r*=x;return r;}
    // Q^v / b^e. For free connected components remove one factor Q.
    L scale(int v,int e)const{
        assert(v>=0&&v<=15&&e>=0&&e<=2*v);
        return ipow(Q/(beta*beta),v)*ipow(beta,2*v-e);
    }
    BigPlane(const Board&b,int qden,int p,int den,int num):B(b),beta(den),Q(qden),numer(num),zn(p),T(B.lists.size()),values(B.reps.size()){
        assert(2<=Q&&Q<=100&&beta>0&&beta<=10&&Q%(beta*beta)==0);
        assert(zn>0&&zn<=10&&zn*Q/beta<=10);
        assert(numer==1||(numer==4&&Q==9&&p==2&&beta==3)||(numer==3&&Q==4&&p==3&&beta==2));
        power[0]=1;for(int i=1;i<=18;i++)power[i]=power[i-1]*(zn+beta);
        for(int i=0;i<=9;i++)attach[i]=power[i]-ipow(beta,i);
        for(int s:B.sets){
            L z=power[B.deg[s]];
            for(int c:B.rec[s])if(c!=s){
                int u=s^c,shift=B.deg[s]-B.deg[c]-B.deg[u];
                L v=conn[c]*power[B.deg[u]]*ipow(beta,shift);
                assert(z>=v);z-=v;
            }
            conn[s]=z;
            empty[s]=conn[s]*numer*scale(popcount(unsigned(s))-1,B.deg[s]);
        }
    }
    void kernels(int n){
        k=n;k2=k*k;
        Signed d=Q,f=Signed(numer)*Signed(ipow(Q,9-k));
        for(int i=1;i<k;i++)f*=numer-d*i;
        auto lift=[&](Signed num,Signed den){
            assert((f*num)%den==0);return Wide::from_signed(f*num/den);
        };
        Wide h2=k>=2?lift(-d,numer-d):0;
        Wide h3=k>=3?lift(2*d*d,(numer-d)*(numer-2*d)):0;
        Wide h4=k>=4?lift((numer-6*d)*d*d,(numer-d)*(numer-2*d)*(numer-3*d)):0;
        factor=Wide::from_signed(f);
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            psi[i*k+j]=i==j?factor:h2;
            for(int l=0;l<k;l++)for(int r=0;r<k;r++){
                Wide a;
                if(i==j||l==r)a=i==j&&l==r?factor:h2;
                else{
                    int c=(i==l)+(i==r)+(j==l)+(j==r);
                    a=c==2?h2:c==1?h3:h4;
                }
                K[i][j][l][r]=a;A[i*k+j][l*k+r]=a;M[i*k+l][j*k+r]=a;
            }
        }
    }
    void plane(const Part&p){
        for(int s:B.sets){
            int n[9]={};int m=0;
            each(s&511,[&](int u){++n[p[u]];m|=1<<p[u];});nonzero[s]=m;
            L z=empty[s];
            each(m,[&](int x){
                int e=B.deg[s]+n[x];
                w[s].v[x]=conn[s]*attach[n[x]]*scale(popcount(unsigned(s)),e);z+=w[s].v[x];
            });
            weight[s]=z;
        }
        Z[0]=1;
        for(int s=1;s<N;s++){
            L z=0;for(int a:B.rec[s])z+=weight[a]*Z[s^a];
            Z[s]=z;assert(z>0&&z<(L(1)<<94));
        }
        unmarked[0]=1;
        for(int j=1;j<4;j++)unmarked[j]=unmarked[j-1]*Z[ALL];
    }
    void pairs(const Part&p){
        fill_n(one,24,Vector<L>{});
        for(auto&r:P)fill_n(r,24,Matrix<L>{});
        for(int i=0;i<9;i++)one[15+i].v[p[i]]=1;
        for(int s:B.sets){
            L z=Z[ALL^s],e=empty[s]*z;
            for(unsigned a=s;a;a&=a-1){
                int i=countr_zero(a);each(a&(a-1),[&](int j){P[i][j].c+=e;});
            }
            each(nonzero[s],[&](int l){
                L v=z*w[s].v[l];
                for(unsigned a=s;a;a&=a-1){
                    int i=countr_zero(a);one[i].v[l]+=v;
                    each(a&(a-1),[&](int j){P[i][j].a[l*k+l]+=v;});
                }
            });
        }
        // Sum over the second component first, by its marked vertex.
        // Then multiply once per label of the first component.
        for(int s:B.sets)if(nonzero[s]){
            L right[15][9]={};
            for(int t:B.mates[s]){
                L z=Z[ALL^s^t];
                each(nonzero[t],[&](int l){
                    L v=z*w[t].v[l];each(t,[&](int j){right[j][l]+=v;});
                });
            }
            each(s,[&](int i){
                for(int j=i+1;j<15;j++)if(!(s>>j&1)){
                    each(nonzero[s],[&](int l){
                        L *dst=P[i][j].a+l*k;
                        for(int h=0;h<k;h++)dst[h]+=right[j][h]*w[s].v[l];
                    });
                }
            });
        }
        for(int i=0;i<24;i++)for(int j=i+1;j<24;j++){
            Matrix<L>&t=P[i][j];P[j][i].c=t.c;
            if(j>=15)for(int l=0;l<k;l++)t.a[l*k+p[j-15]]=one[i].v[l];
            for(int u=0;u<k;u++)for(int v=0;v<k;v++)P[j][i].a[v*k+u]=t.a[u*k+v];
            for(int a=0;a<k2;a++){
                Wide r=t.c*psi[a],m=0;
                for(int l=0;l<k2;l++){
                    r+=A[a][l]*t.a[l];m+=M[a][l]*t.a[l];
                }
                S[i][j].a[a]=S[j][i].a[a]=r;D[i][j].a[a]=D[j][i].a[(a%k)*k+a/k]=m;
            }
            S[i][j].c=S[j][i].c=S[i][j].a[0];
            direct[i][j]=direct[j][i]=S[i][j].c*unmarked[i>=15?3:2];
        }
        for(int i=0;i<15;i++)for(int j=0;j<15;j++){
            Wide x=0;outer[i][j].c=0;
            for(int u=0;u<k;u++)for(int v=0;v<k;v++){
                Wide a=Wide(one[i].v[u])*one[j].v[v];
                outer[i][j].a[u*k+v]=a;x+=a*psi[u*k+v];
            }
            inter[i][j]=x*unmarked[1];
        }
    }
    void triples(){
        for(size_t h=0;h<B.lists.size();h++){
            auto&r=B.lists[h];Tensor u{};
            for(int a:r.same)each(nonzero[a],[&](int i){u.a[i][i][i]+=w[a].v[i]*Z[ALL^a];});
            for(auto [a,b,p]:r.two){
                L z=Z[ALL^a^b];
                each(nonzero[b],[&](int j){
                    L v=z*w[b].v[j];u.b[p][j]+=v*empty[a];
                    each(nonzero[a],[&](int i){u.a[p==0?j:i][p==1?j:i][p==2?j:i]+=v*w[a].v[i];});
                });
            }
            for(auto [a,b,c]:r.three){
                L z=Z[ALL^a^b^c];
                each(nonzero[a],[&](int i){
                    L x=z*w[a].v[i];
                    each(nonzero[b],[&](int j){
                        L y=x*w[b].v[j];
                        each(nonzero[c],[&](int l){u.a[i][j][l]+=y*w[c].v[l];});
                    });
                });
            }
            for(int p=0;p<3;p++)for(int l=0;l<k;l++){
                Wide v=0;
                for(int i=0;i<k;i++){
                    v+=u.b[p][i]*psi[i*k+l];
                    for(int j=0;j<k;j++)for(int r=0;r<k;r++){
                        L a=p==0?u.a[i][j][r]:p==1?u.a[j][i][r]:u.a[j][r][i];
                        v+=a*K[j][r][i][l];
                    }
                }
                T[h].r[p].v[l]=v;
            }
        }
    }
    Wide pairmoment(Mark a,Mark b) const{
        if(a.plane==b.plane||a.plane==3||b.plane==3)return direct[a.v][b.v];
        return inter[a.v][b.v];
    }
    void score(const Task&t,Sum&R)const{
        auto &m=t.A;auto[a,b,c,d]=t.ord;
        int u=m[a].v,v=m[b].v,x=m[c].v,y=m[d].v;Wide f=unmarked[t.power];
        for(int j=0;j<3;j++){
            R.X[j]+=pairmoment(m[0],m[1+j]);
            R.Y[j]+=pairmoment(m[1+(j+1)%3],m[1+(j+2)%3]);
        }
        if(t.hard){
            auto &h=T[B.tid[u][v][x]];
            for(int j=0;j<3;j++){
                Wide s=0;for(int l=0;l<k;l++)s+=h.r[j].v[l]*one[y].v[l];
                R.XY[(t.ord[j]^d)-1]+=s*f;
            }
        }else{
            auto product=[&](const auto&Y){
                auto &U=S[u][v],&V=D[u][v],&R2=D[v][u];
                Wide i=U.c*Y.c,j=0,r=0;
                for(int l=0;l<k2;l++){
                    i+=U.a[l]*Y.a[l];j+=V.a[l]*Y.a[l];r+=R2.a[l]*Y.a[l];
                }
                R.XY[(a^b)-1]+=i*f;R.XY[(a^c)-1]+=j*f;R.XY[(a^d)-1]+=r*f;
            };
            if(m[c].plane==m[d].plane||x>=15||y>=15)product(P[x][y]);
            else product(outer[x][y]);
        }
    }
    void run(string path){
        int j=0,raw=0;
        for(auto&o:B.orbs){
            kernels(o.k);plane(o.p);pairs(o.p);triples();
            total+=unmarked[3]*factor*o.s.size();
            for(int perm:o.s){
                ++raw;auto&v=B.task[perm];
                for(size_t i=0;i<v.size();i++)score(v[i],values[i]);
            }
            if(++j%50==0)cout<<"RATIONAL classes="<<j<<" raw="<<raw<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        assert(raw==21147);
        ofstream out(path);assert(out);
        L factor54=ipow(numer,27)*ipow(numer,27);
        out<<numer<<" "<<Q<<" "<<zn<<" "<<beta<<" "<<256<<" "<<decimal(Wide(factor54))<<" "<<decimal(total)<<"\n";
        for(int i=0;i<int(values.size());i++)for(int r=0;r<3;r++){
            auto&v=values[i];
            out<<i<<" "<<r<<" "<<decimal(v.X[r])<<" "<<decimal(v.Y[r])<<" "<<decimal(v.XY[r])<<"\n";
        }
        out.flush();assert(out);
        cout<<"DONE RATIONAL q="<<numer<<"/"<<Q<<" z="<<zn<<"/"<<beta<<" total mod 2^256="<<decimal(total)
            <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc==2&&string(argv[1])=="--test"){test_products();return 0;}
    if(argc!=5&&argc!=6)return 2;
    static Board b;static BigPlane D(b,stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),argc==6?stoi(argv[5]):1);
    D.run(argv[4]);
}
