#define ENDS_LIBRARY
#include "ends.cpp"
// Lower bound on F2/tau from disjoint arms of all minimum overlap trees.
// A fixed pair of arms is counted once irrespective of its number of bridges.
constexpr int denomFactor=2520;
constexpr long long W=14348907LL*denomFactor; // 3^15 * lcm(3,...,10)
int main(int argc,char **argv){
    for(int h=1;h<argc;++h){
        string name=argv[h];Graph g(name);auto reps=readreps(name);Counter C(g);
        ifstream in("results/"+name+".low");ofstream out("results/"+name+".forest");
        long long cov=0,smallest=W*100,def=0;int M=0;
        for(auto r:reps)for(int p=0;p<3;++p){
            Quad z;int mult,D,L,T,i1,i2,i3;
            in>>z[0]>>z[1]>>z[2]>>z[3]>>mult>>D>>L>>T>>i1>>i2>>i3;
            assert(in&&z==permq(r.q,p)&&r.mult==mult&&L<=16);
            int count=0,arms=0;long long lower=0;
            for(int sw=0;sw<2;++sw){
                auto [a,b,c,d]=z;
                for(int i=g.d[a][c];i<=L-1-g.d[b][d];i+=2)
                    for(int j=g.d[b][d];j<=L-1-i;j+=2){
                        int k=L-i-j;
                        if(k>g.diam)continue;
                        auto&u=C.get(a,c,i);auto&v=C.get(b,d,j);
                        long long den=min(i,j)+3;
                        for(int s=0;s<i+j;++s)den*=3;
                        assert(W%den==0);
                        for(auto l:u)for(auto t:v){
                            if(l.vertices&t.vertices)continue;
                            int ways=0;
                            for(Bits X=l.vertices;X;X&=X-1){
                                int x=low(X);
                                for(Bits Y=t.vertices&g.shell[x][k];Y;Y&=Y-1)ways+=g.s[x][low(Y)];
                            }
                            if(ways){++arms;count+=ways;lower+=W/den;}
                        }
                    }
                swap(z[2],z[3]);
            }
            int d1=g.d[z[0]][z[1]],d2=g.d[z[2]][z[3]];
            assert(count==T&&lower>0&&D==d1+d2);
            for(int x:z)out<<x<<" ";
            out<<mult<<" "<<d1<<" "<<d2<<" "<<arms<<" "<<lower<<" "<<W<<"\n";
            cov+=mult;smallest=min(smallest,lower);M=max(M,d1*d2);
            if(Bits(lower)*1000000000<=Bits(W)*d1*d2)def+=mult;
        }
        cout<<name<<" paired="<<cov<<" min_lower="<<smallest<<"/"<<W<<" max_distance_product="<<M<<" below_t1e9_preliminary="<<def<<endl;
    }
}
