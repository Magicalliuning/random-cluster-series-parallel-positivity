// Exact signed Taylor coefficients at the sum of the two distances,
// including the cases beyond the girth. All arithmetic is checked.
#include "lawio.hpp"
using I=__int128_t;
constexpr int N=22;
using R=array<I,N>;
using Table=array<R,N>;
string digits(I x){
    if(x<0)return "-"+digits(-x);
    string s;
    do{s+=char('0'+x%10);x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
I mul(I x,I y){I a;if(__builtin_mul_overflow(x,y,&a))throw overflow_error("product");return a;}
void add(I &x,I y){if(__builtin_add_overflow(x,y,&x))throw overflow_error("sum");}
int length(const R&r){int z=N-1;while(z>0&&!r[z])z--;return z;}
string fmt(const R&r){
    string s=digits(r[0]);for(int h=1;h<=length(r);h++)s+=","+digits(r[h]);return s;
}
// Abel's identity is exact when all prefix sums have one sign.
// Fall back to Bernstein coefficients and then to an explicit flag.
int sign(R r){
    int len=length(r);I s=0;bool pos=false,neg=false;
    for(int i=0;i<=len;i++){add(s,r[i]);pos|=s>0;neg|=s<0;}
    if(!pos||!neg)return int(pos)-int(neg);
    for(int i=1;i<=len;i++)for(int j=i;j>0;j--)add(r[j],r[j-1]);
    if(*min_element(r.begin(),r.end())>=0)return 1;
    if(*max_element(r.begin(),r.end())<=0)return -1;
    return 2;
}
struct Data{
    int d,l,t,overlap,mult;
    int64_t cov[N],det[N];
};
struct Mon{int k,h;I w;};
vector<Mon> terms(const Poly&p,int high){
    vector<Mon> v;
    for(int k=0;k<=high;k++)for(int h=0;h<20;h++)if(p[k+64*h]){
        assert(h<=k);v.push_back({k,h,I(p[k+64*h])});
    }
    return v;
}
void conv(Table&r,int K,const Poly&x,const Poly&y,int s){
    auto a=terms(x,K),b=terms(y,K);
    for(auto [i,f,c]:a)for(auto [j,h,d]:b){
        if(i+j>K)break;
        add(r[i+j][f+h],mul(c*s,d));
    }
}
int main(int argc,char**argv){
    for(int arg=1;arg<argc;arg++){
        string name=argv[arg];Graph g(name);auto reps=readreps(name);
        ifstream f("results/"+name+".low");ifstream h("results/"+name+".short");
        vector<Data> want;int K=0;
        for(auto&r:reps)for(int j=0;j<3;j++){
            Quad q,y;int m,d,l,t,sh,ov,geo,n,dd,ll,b;
            f>>q[0]>>q[1]>>q[2]>>q[3]>>m>>d>>l>>t>>sh>>ov>>geo;
            h>>y[0]>>y[1]>>y[2]>>y[3]>>n>>dd>>ll>>b;
            assert(f&&h&&q==permq(r.q,j)&&y==q&&m==r.mult&&m==n&&d==dd&&l==ll&&b==g.girth);
            Data v{d,l,t,sh,m,{},{}};
            int64_t tmp;
            for(int i=1;i<b;i++)h>>tmp;
            for(int i=1;i<b;i++)h>>v.cov[i];
            for(int i=1;i<b;i++)h>>v.det[i];
            assert(h);want.push_back(v);
            K=max({K,d,l+1,b-1});
        }
        assert(K<N);
        Bin in("laws/"+name+".bin","rb");Law Z{};Meta meta;
        Table norm{};vector<Mon> nz;
        int cnt=0,vis=0;vector<bool>seen(reps.size());
        ofstream out("results/"+name+".distance");
        out<<"id p mult d L geo det_d cov_d cov_L1 sign_d sign_L1\n";
        int sd[4]={},sl[4]={},fr[3]={},geo_neg=0;
        while(in.read(meta,Z)){
            assert(meta.id<reps.size()&&!seen[meta.id]);seen[meta.id]=true;
            if(vis++==0){
                conv(norm,K,in.total,in.total,1);
                assert(norm[0][0]==1);
                for(int j=1;j<=K;j++)for(int u=0;u<=j;u++)if(norm[j][u])nz.push_back({j,u,norm[j][u]});
            }
            for(int p=0;p<3;++p){
                auto &v=want[3*meta.id+p];
                int top=max({v.d,v.l+1,g.girth-1});auto&z=Z[p];
                Table det{};
                conv(det,top,z[0],z[3],1);conv(det,top,z[1],z[2],-1);
                Table cov=det;
                for(int j=1;j<=top;j++){
                    int deg=length(cov[j]);
                    if(j<v.l)assert(!deg&&!cov[j][0]);
                    if(j==v.l)assert(!deg&&cov[j][0]==v.t);
                    if(j<g.girth){
                        assert(!deg&&cov[j][0]==v.cov[j]&&!length(det[j])&&det[j][0]==v.det[j]);
                    }
                    for(I c:det[j])assert(c>=0);
                    for(int d=0;d<=deg;d++)if(cov[j][d]){
                        for(auto [k,h,c]:nz){
                            if(j+k>top)break;
                            assert(d+h<N);
                            add(cov[j+k][d+h],mul(-c,cov[j][d]));
                        }
                    }
                }
                int a=sign(cov[v.d]),b=sign(cov[v.l+1]);
                int u=(cov[v.d][0]>0)-(cov[v.d][0]<0);
                if(a<0||u<0||a==2)assert(v.l<v.d);
                if(a<0&&!v.overlap)geo_neg+=v.mult;
                sd[1+a]+=v.mult;sl[1+b]+=v.mult;fr[1+u]+=v.mult;
                out<<meta.id<<" "<<p<<" "<<v.mult<<" "<<v.d<<" "<<v.l<<" "<<v.overlap<<" "
                   <<fmt(det[v.d])<<" "<<fmt(cov[v.d])<<" "<<fmt(cov[v.l+1])<<" "<<a<<" "<<b<<"\n";
                cnt+=v.mult;
            }
        }
        assert(vis==int(reps.size())&&out);
        cout<<name<<" through="<<K<<" paired="<<cnt<<" cov_d[-,0,+,?]="
            <<sd[0]<<","<<sd[1]<<","<<sd[2]<<","<<sd[3]<<" neg_without_geo="<<geo_neg
            <<" at0="<<fr[0]<<","<<fr[1]<<","<<fr[2]<<" cov_L1="
            <<sl[0]<<","<<sl[1]<<","<<sl[2]<<","<<sl[3]<<endl;
    }
}
