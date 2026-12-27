#include "graph.hpp"
using Perm=array<uint8_t,MX>;
struct Autos{
    const Graph &g;
    vector<Perm> aut;
    using Cells=array<Bits,MX>;
    long long nodes=0;
    void run(const Cells &c){
        ++nodes;
        int a=-1,best=999;
        Bits chosen=0;
        for(int i=0;i<g.n;++i){
            int s=pop(c[i]);
            if(!s)return;
            if(s==1){
                if(chosen&c[i])return;
                chosen|=c[i];
            }else if(s<best)best=s,a=i;
        }
        if(a<0){
            Perm p={};
            for(int i=0;i<g.n;++i)p[i]=low(c[i]);
            for(auto [u,v]:g.e)if(!(g.nb[p[u]]&B(p[v])))return;
            aut.push_back(p);
            return;
        }
        for(Bits m=c[a]&~chosen;m;m&=m-1){
            int x=low(m);Cells t;
            bool ok=true;
            for(int i=0;i<g.n;++i){
                t[i]=c[i]&g.shell[x][g.d[a][i]];
                if(!t[i]){ok=false;break;}
            }
            if(ok)run(t);
        }
    }
    Autos(const Graph&g):g(g){
        Cells t;
        for(int i=0;i<g.n;++i)t[i]=g.all;
        run(t);assert(!aut.empty());
    }
};
int C[MX][5];
int rank4(Quad q){return q[0]+C[q[1]][2]+C[q[2]][3]+C[q[3]][4];}
void generate(string name){
    Graph g(name);Autos A(g);
    ofstream out("data/"+name+".reps"),gen("data/"+name+".aut");
    for(auto&p:A.aut){for(int x=0;x<g.n;++x)gen<<int(p[x])<<" ";gen<<"\n";}
    vector<uint8_t> seen(C[g.n][4]);
    vector<Rep> reps;long long tot=0,anti=0;
    for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)for(int c=b+1;c<g.n;++c)for(int d=c+1;d<g.n;++d){
        Quad q={a,b,c,d};
        if(seen[rank4(q)])continue;
        int m=0;
        for(auto&p:A.aut){
            Quad r={p[a],p[b],p[c],p[d]};
            sort(r.begin(),r.end());
            auto &mark=seen[rank4(r)];
            if(!mark){mark=1;++m;}
        }
        assert(m>0&&A.aut.size()%m==0);
        reps.push_back({q,m});tot+=m;
        for(int i=0;i<3;++i){
            auto [u,v,w,x]=permq(q,i);
            if(g.d[u][v]==g.diam&&g.d[w][x]==g.diam)anti+=m;
        }
    }
    assert(tot==C[g.n][4]);
    stable_sort(reps.begin(),reps.end(),[&g](const Rep &x,const Rep &y){return g.sep(x.q)>g.sep(y.q);});
    for(auto&r:reps){for(int i:r.q)out<<i<<" ";out<<r.mult<<"\n";}
    cout<<name<<" n="<<g.n<<" girth="<<g.girth<<" diameter="<<g.diam<<" aut="<<A.aut.size()<<" nodes="<<A.nodes
        <<" reps="<<reps.size()<<" paired="<<3*tot<<" diam_diam="<<anti<<endl;
}
int main(int argc,char**argv){
    for(int i=0;i<MX;++i){C[i][0]=1;for(int j=1;j<5&&j<=i;++j)C[i][j]=C[i-1][j-1]+C[i-1][j];}
    for(int i=1;i<argc;++i)generate(argv[i]);
}
