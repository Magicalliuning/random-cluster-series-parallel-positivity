// Second Taylor coefficient on simple bipartite graphs of girth >=6.
// Count exact trees of lengths L and L+1, and pairs of one-edge rungs.
#define ENDS_LIBRARY
#include "ends.cpp"
#include <sstream>
using I=int64_t;
int main(int argc,char**argv){
    for(int i=1;i<argc;i++){
        string name=argv[i];Graph g(name);Counter paths(g);auto reps=readreps(name);
        ifstream in("results/"+name+".low");
        ifstream law("results/"+name+".distance");
        ofstream out("results/"+name+".low2");
        vector<string> ref(3*reps.size());
        if(law){
            string line;getline(law,line);int k=0;
            while(getline(law,line)){
                istringstream r(line);int a,b,d;string u;
                r>>a>>b;
                for(int t=0;t<4;t++)r>>d;
                r>>u>>u>>u;assert(r&&ref[3*a+b].empty());
                ref[3*a+b]=u;++k;
            }
            assert(k==int(ref.size()));
        }
        I count=0,uni=0,negative=0,zero=0,positive=0,mixed=0,checked=0;
        for(int n=0;n<int(reps.size());n++)for(int p=0;p<3;p++){
            Quad z;int mult,D,L,T,sh,ol,geo;
            in>>z[0]>>z[1]>>z[2]>>z[3]>>mult>>D>>L>>T>>sh>>ol>>geo;
            assert(in&&z==permq(reps[n].q,p)&&mult==reps[n].mult);
            I n1=0,n2=0,common1=0,U=0;
            for(int sw=0;sw<2;sw++){
                auto [a,b,c,d]=z;
                for(int h=g.d[a][c];h<=L-g.d[b][d];h+=2)
                    for(int j=g.d[b][d];j<=L-h;j+=2){
                        int k=L+1-h-j;
                        if(k>g.diam+1)continue;
                        auto&u=paths.get(a,c,h);auto&v=paths.get(b,d,j);
                        for(auto A:u)for(auto B:v){
                            Bits P=A.vertices,Q=B.vertices;
                            if(P&Q)continue;
                            I rungs=0;
                            for(Bits X=P;X;X&=X-1){
                                int x=low(X);
                                if(k>1)for(Bits Y=Q&g.shell[x][k-1];Y;Y&=Y-1){
                                    int y=low(Y);n1+=g.s[x][y];
                                    if(k==2)++rungs;
                                }
                                if(k<=g.diam)for(Bits Y=Q&g.shell[x][k];Y;Y&=Y-1){
                                    int y=low(Y),num=g.s[x][y];
                                    // Internal hits can occur only one step from
                                    // an end, and cannot occur at both ends.
                                    if(k>1){
                                        for(Bits V=P&g.nb[x]&g.shell[y][k-1];V;V&=V-1)num-=g.s[low(V)][y];
                                        for(Bits V=Q&g.nb[y]&g.shell[x][k-1];V;V&=V-1)num-=g.s[low(V)][x];
                                    }
                                    assert(num>=0);n2+=num;
                                }
                            }
                            common1+=rungs;U+=rungs*(rungs-1)/2;
                        }
                    }
                swap(z[2],z[3]);
            }
            assert(n1==T&&0<=common1&&common1<=n1);
            I c=n2-L*n1-common1-3*U;
            I e=c+2*g.m*n1;
            assert(e>=0);
            string want=to_string(c)+(U?","+to_string(U):"");
            if(!ref[3*n+p].empty()){
                if(ref[3*n+p]!=want){cerr<<"MISMATCH "<<name<<" "<<n<<" "<<p<<" exact="<<ref[3*n+p]<<" tree="<<want<<endl;return 3;}
                checked+=mult;
            }
            for(int j:z)out<<j<<" ";
            out<<mult<<" "<<L<<" "<<T<<" "<<common1<<" "<<n2<<" "<<U<<" "<<c<<" "<<e<<"\n";
            count+=mult;uni+=mult*(U>0);
            if(c>=0) (c||U?positive:zero)+=mult;
            else (c+U<=0?negative:mixed)+=mult;
        }
        assert(count==negative+zero+positive+mixed);
        cout<<name<<" paired="<<count<<" unicyclic="<<uni<<" next[-,0,+,mixed]="<<negative<<","<<zero<<","<<positive<<","<<mixed
            <<" exact_overlap="<<checked<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
