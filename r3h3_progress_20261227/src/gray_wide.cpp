// Exact 192-bit residues for larger Gray parameters. The mathematical
// answer is recovered uniquely by comparing with the independent total.
// All 64-bit layer values have a separate integer upper bound.
#define BOARD_ONLY
#include "gray.cpp"
using Signed=__int128_t;
struct Wide {
    L low;
    W high;
    constexpr Wide(W a=0):low(a),high(0){}
    constexpr Wide(L a,W b):low(a),high(b){}
    static Wide from_signed(Signed a){return Wide(L(a),a<0?~W(0):0);}
    Wide& operator+=(Wide y){
        low+=y.low;high+=y.high+(low<y.low);return *this;
    }
    friend Wide operator*(const Wide&x,W y){
        L a=L(W(x.low))*y,b=L(W(x.low>>64))*y+(a>>64);
        return Wide(W(a)|(b<<64),W(b>>64)+x.high*y);
    }
    friend Wide operator*(W x,const Wide&y){return y*x;}
    friend Wide operator*(const Wide&x,const Wide&y){
        Wide z=x*W(y.low);
        L a=L(W(x.low))*W(y.low>>64)+(z.low>>64);
        z.low=W(z.low)|(a<<64);
        z.high+=W(a>>64)+W(x.low>>64)*W(y.low>>64)+W(x.low)*y.high;
        return z;
    }
};
string decimal(Wide n){
    string out;
    do {
        W t=n.high%10;n.high/=10;
        L v=(L(t)<<64)|(n.low>>64);W m=v/10;t=v%10;
        v=(L(t)<<64)|W(n.low);n.low=(L(m)<<64)|(v/10);
        out.push_back(char('0'+v%10));
    }while(n.low||n.high);
    reverse(out.begin(),out.end());return out;
}
template<class T>struct Vector{T v[9];};
template<class T>struct Matrix{T a[81],c;};
struct Tensor{W a[9][9][9];W b[3][9];};
struct Sum{Wide X[3],Y[3],XY[3];};
struct Triple{Vector<Wide> r[3];};
struct BigPlane{
    const Board&B;
    int alpha[N],beta,Q,k,k2,numer,zn;
    W conn[N],empty[N],Z[N],weight[N],attach[10],power[19];
    int nonzero[N];
    Vector<W> w[N],one[24];
    Matrix<W>P[24][24];
    Matrix<Wide>S[24][24],D[24][24],outer[15][15];
    Wide K[9][9][9][9],A[81][81],M[81][81],psi[81],factor;
    Wide total=0,unmarked[4],direct[24][24],inter[15][15];
    vector<Triple> T;
    vector<Sum> values;
    BigPlane(const Board&b,int num,int a,int p,int h):B(b),beta(h),Q(a),numer(num),zn(p),T(B.lists.size()),values(B.reps.size()){
        assert(a>=1 && a<=2 && num>0 && num<(1<<a) && (num&1));
        assert(0<=h && h<=1 && p>=1 && p<=3 && (h==0||p%2));
        // For z=p/2 assign a unit of the denominator per edge. Each
        // internal point needs 2 slots (its spoke and one planar edge).
        // Assign the diagonal to points for row stars, off-diagonal
        // to points for column stars. Row lines need 2, columns 1.
        // A free cluster has at least one spare slot for q.
        for(int s=0;s<N;s++){
            int v=popcount(unsigned(s));
            alpha[s]=(a==1&&h==1)?2*v-popcount(unsigned(s>>12)):a*v;
        }
        // A full layer with all weights replaced by 1 for the component
        // factors bounds any partial sum and any labelled subevent.
        L lim=L(1)<<(alpha[ALL]-27*h);
        for(int i=0;i<27;i++)lim*=p+(1<<h);
        assert(lim<(L(1)<<64));
        power[0]=1;for(int i=1;i<=18;i++)power[i]=power[i-1]*(p+(W(1)<<beta));
        for(int i=0;i<=9;i++)attach[i]=power[i]-(W(1)<<(i*beta));
        for(int s:B.sets){
            W z=power[B.deg[s]];
            for(int c:B.rec[s])if(c!=s){
                int u=s^c,shift=(B.deg[s]-B.deg[c]-B.deg[u])*beta;
                W v=(conn[c]*power[B.deg[u]])<<shift;
                assert(z>=v);z-=v;
            }
            conn[s]=z;
            int shift=alpha[s]-beta*B.deg[s]-Q;
            assert(shift>=0);empty[s]=(conn[s]*numer)<<shift;
        }
    }
    void kernels(int n){
        k=n;k2=k*k;
        Signed d=1<<Q,f=Signed(numer)<<(Q*(9-k));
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
            W z=empty[s];
            each(m,[&](int x){
                int shift=alpha[s]-beta*(B.deg[s]+n[x]);
                assert(shift>=0);
                w[s].v[x]=(conn[s]*attach[n[x]])<<shift;z+=w[s].v[x];
            });
            weight[s]=z;
        }
        Z[0]=1;
        for(int s=1;s<N;s++){
            W z=0;for(int a:B.rec[s])z+=weight[a]*Z[s^a];
            Z[s]=z;
        }
        unmarked[0]=1;
        for(int j=1;j<4;j++)unmarked[j]=unmarked[j-1]*Z[ALL];
    }
    void pairs(const Part&p){
        fill_n(one,24,Vector<W>{});
        for(auto&r:P)fill_n(r,24,Matrix<W>{});
        for(int i=0;i<9;i++)one[15+i].v[p[i]]=1;
        for(int s:B.sets){
            W z=Z[ALL^s],e=empty[s]*z;
            for(unsigned a=s;a;a&=a-1){
                int i=countr_zero(a);each(a&(a-1),[&](int j){P[i][j].c+=e;});
            }
            each(nonzero[s],[&](int l){
                W v=z*w[s].v[l];
                for(unsigned a=s;a;a&=a-1){
                    int i=countr_zero(a);one[i].v[l]+=v;
                    each(a&(a-1),[&](int j){P[i][j].a[l*k+l]+=v;});
                }
            });
        }
        // Sum over the second component first, by its marked vertex.
        // Then multiply once per label of the first component.
        for(int s:B.sets)if(nonzero[s]){
            W right[15][9]={};
            for(int t:B.mates[s]){
                W z=Z[ALL^s^t];
                each(nonzero[t],[&](int l){
                    W v=z*w[t].v[l];each(t,[&](int j){right[j][l]+=v;});
                });
            }
            each(s,[&](int i){
                for(int j=i+1;j<15;j++)if(!(s>>j&1)){
                    each(nonzero[s],[&](int l){
                        W *dst=P[i][j].a+l*k;
                        for(int h=0;h<k;h++)dst[h]+=right[j][h]*w[s].v[l];
                    });
                }
            });
        }
        for(int i=0;i<24;i++)for(int j=i+1;j<24;j++){
            Matrix<W>&t=P[i][j];P[j][i].c=t.c;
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
                W z=Z[ALL^a^b];
                each(nonzero[b],[&](int j){
                    W v=z*w[b].v[j];u.b[p][j]+=v*empty[a];
                    each(nonzero[a],[&](int i){u.a[p==0?j:i][p==1?j:i][p==2?j:i]+=v*w[a].v[i];});
                });
            }
            for(auto [a,b,c]:r.three){
                W z=Z[ALL^a^b^c];
                each(nonzero[a],[&](int i){
                    W x=z*w[a].v[i];
                    each(nonzero[b],[&](int j){
                        W y=x*w[b].v[j];
                        each(nonzero[c],[&](int l){u.a[i][j][l]+=y*w[c].v[l];});
                    });
                });
            }
            for(int p=0;p<3;p++)for(int l=0;l<k;l++){
                Wide v=0;
                for(int i=0;i<k;i++){
                    v+=u.b[p][i]*psi[i*k+l];
                    for(int j=0;j<k;j++)for(int r=0;r<k;r++){
                        W a=p==0?u.a[i][j][r]:p==1?u.a[j][i][r]:u.a[j][r][i];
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
            if(++j%50==0)cout<<"WIDE classes="<<j<<" raw="<<raw<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        assert(raw==21147);
        ofstream out(path);assert(out);
        out<<numer<<" "<<Q<<" "<<zn<<" "<<beta<<" "<<3*alpha[ALL]+9*Q<<" "<<decimal(total)<<"\n";
        for(int i=0;i<int(values.size());i++)for(int r=0;r<3;r++){
            auto&v=values[i];
            out<<i<<" "<<r<<" "<<decimal(v.X[r])<<" "<<decimal(v.Y[r])<<" "<<decimal(v.XY[r])<<"\n";
        }
        cout<<"DONE WIDE q="<<numer<<"*2^-"<<Q<<" z="<<zn<<"*2^-"<<beta<<" scaled total="<<decimal(total)
            <<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    static Board b;static BigPlane D(b,stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),stoi(argv[4]));
    D.run(argv[5]);
}
