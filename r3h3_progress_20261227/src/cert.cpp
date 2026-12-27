#include "lawio.hpp"
#include <sstream>
using I=__int128_t;
string decimal(I x){
    if(x<0)return "-"+decimal(-x);
    string s;
    do{s.push_back('0'+x%10);x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
struct End{int D,L,T,H,B;};
vector<End> loadends(string name,const vector<Rep>&reps){
    ifstream f("results/"+name+".low"),h("results/"+name+".high");
    vector<End> V;
    for(auto&r:reps)for(int i=0;i<3;++i){
        Quad a=permq(r.q,i),b,c;int m,n,d,l,t,k,z,u,v,x;
        f>>b[0]>>b[1]>>b[2]>>b[3]>>m>>d>>l>>t>>u>>v>>x;
        h>>c[0]>>c[1]>>c[2]>>c[3]>>n>>k>>z;
        if(!f||!h||a!=b||b!=c||m!=n||m!=r.mult)throw runtime_error("ends misaligned");
        V.push_back({d,l,t,k,z});
    }
    return V;
}
struct Point{
    U a,b,c,d;
    Real q,t,recip=0,w=1.Q;
    int rid=-1,p=-1;
    array<Real,38> low{};
    array<Real,22> high{};
    Real forest=0;
    bool direct=false;
    uint64_t neval=0;
};
struct Grid{
    vector<Point> pts;
    vector<int> change;
    vector<array<Real,40>> powers;
    Grid(){
        ifstream f("data/grid.txt");int i;U a,b,c,d;
        while(f>>i>>a>>b>>c>>d){
            assert(i==int(pts.size())&&b&&a<b&&c&&d);
            Real q=Real(a)/b,t=Real(c)/d;
            if(!i||pts.back().a!=a||pts.back().b!=b){
                change.push_back(i);array<Real,40> ps;ps[0]=1;
                for(int j=1;j<40;++j)ps[j]=ps[j-1]*q;
                powers.push_back(ps);
            }
            pts.push_back({a,b,c,d,q,t});
        }
        assert(pts.size()==781);change.push_back(pts.size());
    }
    void denom(const Poly&z,const Graph&g,int mode){
        for(auto&p:pts){
            Real y=eval(z,p.q,p.t);
            assert(y>0&&finiteq(y));p.recip=1.Q/(y*y);
            Real t[110],q[40];t[0]=q[0]=1;
            for(int j=1;j<=2*g.m;++j)t[j]=t[j-1]*p.t;
            int H=g.m-g.n+1;
            for(int j=1;j<=2*H;++j)q[j]=q[j-1]*p.q;
            for(int j=0;j<g.n;++j)p.low[j]=t[j]*p.recip;
            for(int j=1;j<=H+1;++j)p.high[j]=q[2*H+1-j]*t[2*g.m-j]*p.recip;
            p.forest=t[2*g.n-3]*p.recip;
            // Evaluate the whole determinant at the two requested critical
            // scales, the forest point, and at a fixed middle point.
            p.direct=(!p.a&&p.c==p.d)||(p.a&&(
                fabsq(p.q*p.t-1.Q)<1.e-20Q||fabsq(p.q*p.t-2.Q)<1.e-20Q||
                fabsq(p.q*p.t*p.t-1.Q)<3.e-9Q||
                (p.a==1&&p.b==2&&p.c==p.d)));
            if(mode==3){
                p.direct=(!p.a&&p.c==p.d)||
                    (p.a==1&&p.b==1000000000000ULL&&p.d==1&&
                        (p.c==1000000ULL||p.c==1000000000000ULL||p.c==2000000000000ULL))||
                    (p.a==1&&p.b==4&&p.d==1&&(p.c==2||p.c==4||p.c==8));
            }
        }
    }
};
struct Min{
    Real x=1.Q;int id=-1;
    void upd(Real y,int i){if(y<x){x=y;id=i;}}
};
constexpr int DD=40*128;
struct Term{int ix;U c;};
struct Det{
    I a[DD]={};
    vector<pair<int,Real>> byK[110];
    int rawneg=0,prebad=0,bern_bad=0,neg_forest=0,first=999,last=0;
    I forest1=0;
    void conv(const Poly&x,const Poly&y,int sign){
        vector<Term>v;
        for(int i=0;i<NCO;++i)if(y[i])v.push_back({i+(i&~63),y[i]});
        for(int i=0;i<NCO;++i)if(x[i]){
            I *r=a+i+(i&~63);I u=I(x[i])*sign;
            for(auto [j,c]:v)r[j]+=u*c;
        }
    }
    Det(const array<Poly,4>&Z){conv(Z[3],Z[0],1);conv(Z[1],Z[2],-1);}
    void certify(int m,int n,End e,U tau,U two){
        int r=m-n+1;
        for(int k=0;k<=2*m;++k){
            I pref=0;bool neg=false,bad=false;int l=40,u=-1;
            for(int h=0;h<=2*r;h++){
                I y=a[k+128*h];if(!y)continue;
                first=min(first,k);last=max(last,k);
                l=min(l,h);u=h;
                if(!h){forest1+=y;neg_forest+=y<0;}
                rawneg+=y<0;neg|=y<0;
                pref+=y;bad|=pref<0;
                byK[k].push_back({h,Real(y)});
            }
            if(bad){
                ++prebad;I v[40];
                for(int j=l;j<=u;++j)v[j-l]=a[k+128*j];
                bool of=false;
                for(int end=1;end<=u-l;++end)for(int j=end;j;--j)
                    of|=__builtin_add_overflow(v[j],v[j-1],&v[j]);
                if(of||*min_element(v,v+u-l+1)<0)++bern_bad;
            }
        }
        if(first!=e.L||last!=2*m-e.H||a[first]!=e.T||byK[first].size()!=1||
            a[128*(2*r-e.H+1)+last]!=e.B||byK[last].size()!=1)
            throw runtime_error("leading tree/bond mismatch");
        if(!tau||!two||a[2*n-3]!=I(tau)*two||a[2*n-2]||forest1<=0)
            throw runtime_error("forest mismatch");
    }
    array<Min,3> scan(Grid&grid,string name,int rid,int p){
        array<Min,3> M;
        Real row[110];
        for(int j=0;j<int(grid.powers.size());++j){
            const auto &pow=grid.powers[j];
            for(int k=first;k<=last;++k){
                if(!j){row[k]=Real(a[k]);continue;}
                Real v=0;
                for(auto [h,c]:byK[k])v+=pow[h]*c;
                row[k]=v;
            }
            for(int i=grid.change[j];i<grid.change[j+1];++i){
                auto &x=grid.pts[i];Real val=0;
                int top=j?last:min(last,108);
                for(int k=top;k>=first;--k)val=val*x.t+row[k];
                for(int k=0;k<first;++k)val*=x.t;
                val*=x.recip;
                if(val<0||!finiteq(val)){
                    cerr<<"ALERT "<<name<<" "<<rid<<" "<<p<<" "<<x.a<<"/"<<x.b<<" "<<x.c<<"/"<<x.d<<" "<<qstr(val,33)<<endl;exit(42);
                }
                assert(val>0&&val<=.250000001Q);
                if(val<x.w){x.w=val;x.rid=rid;x.p=p;}
                M[j?0:1].upd(val,i);
                if(j&&x.q>=.01Q&&x.q<=.99Q&&x.t>=.1Q&&x.t<=100.Q)M[2].upd(val,i);
            }
        }
        return M;
    }
    // For a coefficientwise nonnegative determinant, three distinct
    // monomials bound it below on every grid point.  Recheck every
    // competitive value by Horner in binary128. The graph-level minima
    // have an additional exact integer certificate (minimum.py).
    array<Min,3> boundedScan(Grid&grid,string name,int rid,int p,End e,int n,int mode){
        if(rawneg)return scan(grid,name,rid,p);
        assert(e.L<2*n-3&&2*n-3<last&&e.H<22);
        array<Min,3> M;
        Real A=e.T,B=e.B,C=Real(a[2*n-3]),row[110];
        for(int j=int(grid.powers.size())-1;j>=0;--j){
            bool ready=false;
            const auto &pow=grid.powers[j];
            for(int it=grid.change[j];it<grid.change[j+1];++it){
                int i=j?grid.change[j+1]-1-(it-grid.change[j]):it;
                auto &x=grid.pts[i];
                Real lb=A*x.low[e.L]+B*x.high[e.H]+C*x.forest;
                assert(lb>0&&finiteq(lb));
                bool mid=j&&x.q>=.01Q&&x.q<=.99Q&&x.t>=.1Q&&x.t<=100.Q;
                Real incumbent=M[j?0:1].x;
                if(mid&&mode==2)incumbent=max(incumbent,M[2].x);
                if(!x.direct&&lb>incumbent*(1.Q+1.e-22Q))continue;
                if(!ready){
                    for(int k=first;k<=last;++k){
                        if(!j){row[k]=Real(a[k]);continue;}
                        Real v=0;
                        for(auto [h,c]:byK[k])v+=pow[h]*c;
                        row[k]=v;
                    }
                    ready=true;
                }
                Real val=0;
                for(int k=last;k>=first;--k)val=val*x.t+row[k];
                for(int k=0;k<first;++k)val*=x.t;
                val*=x.recip;++x.neval;
                if(val<0||!finiteq(val)){
                    cerr<<"ALERT "<<name<<" "<<rid<<" "<<p<<" "<<x.a<<"/"<<x.b<<" "<<x.c<<"/"<<x.d<<" "<<qstr(val,33)<<endl;exit(42);
                }
                assert(val>0&&val<=.250000001Q&&val>=lb*(1.Q-1.e-22Q));
                if(val<x.w){x.w=val;x.rid=rid;x.p=p;}
                M[j?0:1].upd(val,i);if(mid)M[2].upd(val,i);
            }
        }
        for(auto y:M)assert(y.id>=0);
        return M;
    }
};
void run(string name,string path,string prefix,int do_grid){
    Graph g(name);auto reps=readreps(name);auto ends=loadends(name,reps);
    Grid grid;Bin in(path,"rb");
    ofstream out(prefix+".cert"),bad(prefix+".bad");
    if(!out||!bad)throw runtime_error("output");
    out<<"id p multiplicity width peak states terms rawneg prefixbad bernfail forestneg tau F2 D0at1 Z0at1 rcgrid rcmin fgrid fmin midgrid midmin\n";
    long long raw=0,pre=0,fail=0,fneg=0,covered=0,refs=0,paired_raw=0;
    Law Z{};Meta meta{};U tau=0,Z0=0;
    vector<bool> seen(reps.size());
    ofstream offsets(prefix+".index");
    while(true){
        auto offset=ftell(in.f);
        if(!in.read(meta,Z))break;
        offsets<<meta.id<<" "<<(offset?offset:long(sizeof(Poly)))<<"\n";
        if(!refs){
            if(do_grid)grid.denom(in.total,g,do_grid);
            tau=in.total[g.n-1];
            for(int i=0;i<=g.n-1;++i)Z0+=in.total[i];
            U c=1;
            for(int k=0;k<=g.m;k++){
                U u=0;for(int h=0;h<20;h++)u+=in.total[64*h+k];
                if(u!=c)throw runtime_error("binomial mismatch");
                c=c*(g.m-k)/(k+1);
            }
        }
        ++refs;int id=meta.id;
        if(id>=int(reps.size())||seen[id])throw runtime_error("repeat index");
        seen[id]=true;
        for(int p=0;p<3;p++){
            End e=ends[3*id+p];
            Det D(Z[p]);U two=Z[p][0][g.n-2];
            D.certify(g.m,g.n,e,tau,two);
            int mult=reps[id].mult;covered+=mult;
            raw+=D.rawneg;pre+=D.prebad;fail+=D.bern_bad;fneg+=D.neg_forest;
            paired_raw+=(D.rawneg>0)*mult;
            if(D.bern_bad||D.neg_forest){
                bad<<id<<" "<<p<<"\n";
                for(int k=D.first;k<=D.last;++k){
                    bad<<k;
                    for(int h=0;h<=2*(g.m-g.n+1);++h)bad<<" "<<decimal(D.a[k+128*h]);
                    bad<<"\n";
                }
                bad<<"end\n";
            }
            out<<id<<" "<<p<<" "<<mult<<" "<<meta.width<<" "<<meta.peak<<" "<<meta.nodes<<" "<<meta.work
                <<" "<<D.rawneg<<" "<<D.prebad<<" "<<D.bern_bad<<" "<<D.neg_forest
                <<" "<<tau<<" "<<two<<" "<<decimal(D.forest1)<<" "<<Z0;
            if(do_grid){
                // Mode 3 retains exact certification on all cells but the
                // auxiliary midgrid field is a sample only in that mode.
                auto mins=do_grid>=2?D.boundedScan(grid,name,id,p,e,g.n,do_grid):D.scan(grid,name,id,p);
                for(auto m:mins)out<<" "<<m.id<<" "<<qstr(m.x,24);
            }else out<<" -1 nan -1 nan -1 nan";
            out<<"\n";
        }
        if(refs==1||refs%100==0){
            out.flush();bad.flush();
            cout<<name<<" reps="<<refs<<" covered="<<covered<<" rawnega="<<raw<<" prebad="<<pre<<" unresolved="<<fail<<" forestneg="<<fneg<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    if(do_grid==1){
        ofstream f(prefix+".min");
        for(size_t i=0;i<grid.pts.size();++i){
            auto &x=grid.pts[i];
            f<<i<<" "<<x.rid<<" "<<x.p<<" "<<qstr(x.w,33)<<"\n";
        }
    }else if(do_grid>=2){
        ofstream f(prefix+".checks");U scans=0;
        for(size_t i=0;i<grid.pts.size();++i){
            auto &x=grid.pts[i];
            f<<i<<" "<<x.direct<<" "<<x.neval<<"\n";scans+=x.neval;
        }
        cout<<"binary128 monotone bounds and critical probes: complete evaluations="<<scans<<" of "<<refs*3*grid.pts.size()<<endl;
    }
    cout<<"DONE "<<name<<" reps="<<refs<<" covered="<<covered<<" rawneg="<<raw<<" paired_raw="<<paired_raw<<" prebad="<<pre<<" unresolved="<<fail<<" forestneg="<<fneg<<" tau="<<tau<<" Z0="<<Z0<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    run(argv[1],argv[2],argv[3],stoi(argv[4]));
}
