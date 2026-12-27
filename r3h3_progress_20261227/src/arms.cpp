// Enumerate disjoint cross paths. Rows contain the two masks, in path order
// by marked endpoint pair. Repeated masks must retain path multiplicity.
#define ENDS_LIBRARY
#include "ends.cpp"
int main(int argc,char**argv){
    if(argc<3)return 2;
    int extra=stoi(argv[1]);
    for(int h=2;h<argc;++h){
        string name=argv[h];Graph g(name);auto reps=readreps(name);Counter c(g);
        ifstream in("results/"+name+".low");
        ofstream out("results/"+name+".arms");
        long long count=0;int maxa=0,index=0;
        for(auto r:reps)for(int p=0;p<3;++p,++index){
            Quad z;int mult,D,L,T,i1,i2,i3;
            in>>z[0]>>z[1]>>z[2]>>z[3]>>mult>>D>>L>>T>>i1>>i2>>i3;
            assert(in&&z==permq(r.q,p)&&r.mult==mult&&L<=16);
            int narm=0,num=0;
            for(int sw=0;sw<2;++sw){
                auto [a,b,c1,d]=z;
                const int lim=L-1+extra;
                for(int i=g.d[a][c1];i<=lim-g.d[b][d];i+=2)
                    for(int j=g.d[b][d];j<=lim-i;j+=2){
                        auto&u=c.get(a,c1,i);auto&v=c.get(b,d,j);
                        for(auto l:u)for(auto t:v){
                            Bits P=l.vertices,Q=t.vertices;
                            if(P&Q)continue;
                            assert(pop(P)==i+1&&pop(Q)==j+1);
                            int k=L-i-j;
                            if(k>0&&k<=g.diam)
                                for(Bits X=P;X;X&=X-1){
                                    int x=low(X);
                                    for(Bits y=Q&g.shell[x][k];y;y&=y-1)num+=g.s[x][low(y)];
                                }
                            out<<index<<" "<<sw<<" "<<uint64_t(P>>64)<<" "<<uint64_t(P)<<" "<<uint64_t(Q>>64)<<" "<<uint64_t(Q)<<"\n";
                            ++narm;
                        }
                    }
                swap(z[2],z[3]);
            }
            assert(num==T&&narm>0);count+=narm;maxa=max(maxa,narm);
        }
        cout<<name<<" rows="<<index<<" extra="<<extra<<" arms="<<count<<" max="<<maxa<<endl;
    }
}
