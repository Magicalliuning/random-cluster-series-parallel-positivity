#include "lawio.hpp"
int main(int argc,char**argv){
    for(int arg=1;arg<argc;arg++){
        string name=argv[arg];Graph g(name);auto reps=readreps(name);
        ifstream f("results/"+name+".high2");ifstream h("results/"+name+".forest");
        struct Want{int k,b,x,bridges;U num,den;};
        vector<Want> v;
        for(auto&r:reps)for(int j=0;j<3;j++){
            Quad q,y;int m,k,b,x,z,hb,hm,d1,d2,arms;U num,den;
            f>>q[0]>>q[1]>>q[2]>>q[3]>>m>>k>>b>>x>>z>>hb;
            h>>y[0]>>y[1]>>y[2]>>y[3]>>hm>>d1>>d2>>arms>>num>>den;
            assert(f&&h&&q==permq(r.q,j)&&y==q&&m==r.mult&&m==hm);
            v.push_back({k,b,x,hb,num,den});
        }
        Bin in("laws/"+name+".bin","rb");Law Z{};Meta meta;
        U cnt=0,n=0;vector<bool>seen(reps.size());
        int H=g.m-g.n+1;
        while(in.read(meta,Z)){
            assert(meta.id<reps.size()&&!seen[meta.id]);seen[meta.id]=true;++n;
            for(int p=0;p<3;++p){
                auto [K,B,extra,br,num,den]=v[3*meta.id+p];
                auto &c=Z[p];
                assert(Bits(c[0][g.n-2])*den>=Bits(num)*in.total[g.n-1]);
                __int128_t D[40]={};
                for(int a=0;a<=K+1;++a){
                    int b=K+1-a;
                    for(int x=H-a;x<=H;++x)for(int y=H-b;y<=H;++y){
                        assert(x>=0&&y>=0);
                        int r=x*64+g.m-a,s=y*64+g.m-b;
                        D[x+y]+=__int128_t(c[3][r])*c[0][s]-__int128_t(c[1][r])*c[2][s];
                    }
                }
                for(int q=0;q<=2*H;++q){
                    int target=(q==2*H-K)*((2*g.m-K)*B+extra-br)+(q==2*H-K+1)*br;
                    if(D[q]!=target){
                        cerr<<"MISMATCH "<<name<<" "<<meta.id<<" "<<p<<" h="<<q<<" got="<<int64_t(D[q])<<" expected="<<target<<endl;return 1;
                    }
                }
                cnt+=reps[meta.id].mult;
            }
        }
        assert(n==reps.size());
        cout<<name<<" checked second coefficient and F2 bound, reps="<<n<<" paired="<<cnt<<endl;
    }
}
