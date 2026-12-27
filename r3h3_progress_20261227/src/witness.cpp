// Canonical first successful cross-tree witness. See WITNESSES.md.
// Input arms are treated as vertex sets, not as explicit paths.
#include "graph.hpp"
#include <ctime>
#include <tuple>
using U=uint64_t;
constexpr U unit=U(1)<<56;
constexpr int A=18,K=14,D=9,MaxW=32,L=(A+1)*(A+1);
U times(U x,U y){return U((Bits(x)*y)>>56);}
struct Row{
    int id;
    U mass[L]={},failed[L]={},c[K+1]={},loss[D+1][D+1]={};
};
vector<Row> grid(bool bands){
#ifdef TRANSITIVE
    assert(!bands);
    ifstream f("data/bridge_points.txt");
#else
    ifstream f(bands?"data/witness_intervals.txt":"data/witness_points.txt");
#endif
    U s;int a,k,d,n;f>>s>>a>>k>>d>>n;
    assert(f&&s==unit&&a==A&&k==K&&d==D&&n>0&&n<781);
    vector<Row> t(n);int last=-1;
    for(auto&r:t){
        f>>r.id;assert(r.id>last&&r.id<781);last=r.id;
        for(int i=0;i<=A;i++)for(int j=0;i+j<=A;j++){
            int h=i*(A+1)+j;
            f>>r.mass[h]>>r.failed[h];
            assert(r.mass[h]<=unit&&r.failed[h]<=unit-r.mass[h]);
        }
        for(U&v:r.c)f>>v;
        for(auto &x:r.loss)for(U&v:x)f>>v;
        assert(f&&r.c[1]==unit&&r.mass[0]==unit&&r.failed[0]==0);
        for(int i=2;i<=K;i++)assert(r.c[i]<=r.c[i-1]);
    }
    return t;
}
struct Edges{
    U b[3]={};
    void set(int i){assert(i>=0&&i<192);b[i/64]|=U(1)<<(i%64);}
    int size()const{return popcount(b[0])+popcount(b[1])+popcount(b[2]);}
    Edges operator-(const Edges&z)const{return {b[0]&~z.b[0],b[1]&~z.b[1],b[2]&~z.b[2]};}
    bool operator<(const Edges&z)const{return tie(b[0],b[1],b[2])<tie(z.b[0],z.b[1],z.b[2]);}
    template<class F>void each(F f)const{for(int i=0;i<3;i++)for(U z=b[i];z;z&=z-1)f(64*i+countr_zero(z));}
};
struct W{
    Edges e;int k,len;
    bool operator<(const W&z)const{return tie(k,len,e)<tie(z.k,z.len,z.e);}
};
struct Test{
    int k,one,n;
    array<int,MaxW> fail;
};
struct List{
    vector<Test> v;
    void prepare(const Graph&g,vector<W> cand,int mode){
        // The selection below is a lower-bound heuristic. Any sublist
        // respecting nondecreasing cut size suffices.
        if(mode==1){
            stable_sort(cand.begin(),cand.end(),[](const W&a,const W&b){
                return make_pair(a.len,a.k)<make_pair(b.len,b.k);
            });
            if(cand.size()>MaxW)cand.resize(MaxW);
        }
        if(mode==2){
            stable_sort(cand.begin(),cand.end(),[](const W&a,const W&b){
                return make_pair(a.len+2*a.k,a.k)<make_pair(b.len+2*b.k,b.k);
            });
            if(cand.size()>MaxW)cand.resize(MaxW);
        }
        if(cand.empty())return;
        if(mode==0){
            sort(cand.begin(),cand.end());
            if(cand.size()>MaxW)cand.resize(MaxW);
        }
        // Greedily build a forest in candidate priority order.
        Edges f;int comp[MX];iota(comp,comp+g.n,0);
        for(auto&w:cand)w.e.each([&](int i){
            auto [a,b]=g.e.at(i);int ca=comp[a],cb=comp[b];if(ca==cb)return;
            f.set(i);for(int j=0;j<g.n;j++)if(comp[j]==cb)comp[j]=ca;
        });
        sort(cand.begin(),cand.end());
        auto code=[&](Edges a){
            int y=(a-f).size(),x=a.size()-y;assert(x+y<=A);return x*(A+1)+y;
        };
        for(int i=0;i<int(cand.size());i++){
            auto&x=cand[i];Test t{x.k,code(x.e),i,{}};
            for(int j=0;j<i;j++)t.fail[j]=code(cand[j].e-x.e);
            v.push_back(t);
        }
    }
    U evaluate(const Row&r)const{
        U ans=0;
        for(auto&t:v){
            U a=times(r.c[t.k],r.mass[t.one]);
            for(int j=0;j<t.n&&a;j++)a=times(a,r.failed[t.fail[j]]);
            ans+=a;
        }
        assert(ans<=unit);return ans;
    }
};
struct Group{
    List a[3];
    void prepare(const Graph&g,vector<W>&cand){
        sort(cand.begin(),cand.end());
        cand.erase(unique(cand.begin(),cand.end(),[](const W&u,const W&v){return !(u.e<v.e)&&!(v.e<u.e);}),cand.end());
        for(int i=0;i<3;i++)a[i].prepare(g,cand,i);
    }
    U eval(const Row&r)const{
        U best=0;
        for(auto&v:a)best=max(best,v.evaluate(r));
        return best;
    }
};
struct Record{
    vector<uint8_t> flag;
    U least=~U(0);
    struct Minimum{U value=~U(0);int i=-1,weight=0;};
    Minimum by[D+1][D+1];
    long long paired=0,repcount=0;
    void hit(int id,int weight,U v){
        flag[id/8]|=1u<<(id&7);least=min(least,v);paired+=weight;++repcount;
    }
};
void run(string name,const vector<Row>&grid,bool bands){
    Graph g(name);auto reps=readreps(name);assert(g.diam<=D&&g.m<=192);
    const int count=3*reps.size();
    vector<Record> dst(grid.size());for(auto&w:dst)w.flag.assign((count+7)/8,0);
    ifstream f("results/"+name+".arms");assert(f);
    int ix[MX][MX];for(auto&row:ix)fill(begin(row),end(row),-1);
    for(int i=0;i<g.m;i++){
        auto [a,b]=g.e[i];ix[a][b]=ix[b][a]=i;
    }
    auto tree=[&](Bits X,Edges&S){
        int k=0;for(Bits r=X;r;r&=r-1)k+=pop(g.nb[low(r)]&~X);
        Bits seen=B(low(X)),open=seen;
        while(open){
            int u=low(open);open&=open-1;
            Bits more=X&g.nb[u]&~seen;
            seen|=more;open|=more;
            for(;more;more&=more-1){int v=low(more);assert(ix[u][v]>=0);S.set(ix[u][v]);}
        }
        assert(seen==X);return k;
    };
    int next=-1;f>>next;long long all=0,total=0;
    for(int i=0;i<count;i++){
        auto &rep=reps[i/3];auto marks=permq(rep.q,i%3);
        auto[a,b,c,d]=marks;vector<W> cand[2];int n=0;
        while(next==i){
            int sw;U x,y,v,w;f>>sw>>x>>y>>v>>w;assert(f&&(sw==0||sw==1));
            Bits P=(Bits(x)<<64)|y,Q=(Bits(v)<<64)|w;
            assert(!(P&Q)&&!((P|Q)&~g.all)&&(P&B(a))&&(P&B(sw?d:c))&&(Q&B(b))&&(Q&B(sw?c:d)));
            Edges e;int k1=tree(P,e),k2=tree(Q,e);
            // The surgery can remove the boundary of either tree.
            int k=min(k1,k2),r=pop(P)+pop(Q)-2;
            assert(r==e.size()&&r<=A&&3<=k&&k<=K);
            cand[sw].push_back({e,k,r});
            if(!(f>>next))next=-1;
            ++n;
        }
        assert(n>0);total+=n;all+=rep.mult;
        Group x,y;x.prepare(g,cand[0]);y.prepare(g,cand[1]);
        int l1=g.d[a][b],l2=g.d[c][d];
        for(int j=0;j<int(grid.size());j++){
            auto&r=grid[j];U pen=r.loss[l1][l2];
            auto cap=[&](const Group&g){return g.a[0].v.empty()?U(0):r.c[g.a[0].v[0].k];};
            if(!bands&&cap(x)+cap(y)<=pen)continue;
            U lower=x.eval(r)+y.eval(r);
            if(bands){
                assert(!pen&&l1>0&&l2>0&&lower<=2*unit);
                auto &d=dst[j].by[min(l1,l2)][max(l1,l2)];d.weight+=rep.mult;
                if(lower<d.value){d.i=i;d.value=lower;}
                continue;
            }
            if(lower>pen)dst[j].hit(i,rep.mult,lower-pen);
        }
        if(i%5000==4999)cout<<"WITNESS_SCAN "<<name<<" "<<i+1<<"/"<<count<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    assert(f.eof()&&next==-1);
    if(bands){
        ofstream out("results/"+name+".wbands");assert(out);
        out<<unit<<" "<<count<<" "<<all<<" "<<total<<"\n";int good=0;
        for(int j=0;j<int(grid.size());j++){
            long long size=0;bool pass=true;
            for(int a=1;a<=D;a++)for(int b=a;b<=D;b++){
                auto &d=dst[j].by[a][b];if(d.i==-1)continue;
                assert(d.weight>0);size+=d.weight;pass&=d.value>0;
                out<<grid[j].id<<" "<<a<<" "<<b<<" "<<d.i<<" "<<d.weight<<" "<<d.value<<"\n";
            }
            assert(size==all);good+=pass;
        }
        out.flush();assert(out);
        cout<<"WBANDS "<<name<<" count="<<count<<" through="<<good<<"/"<<grid.size()<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;return;
    }
#ifdef TRANSITIVE
    assert(name=="Heawood" || name=="TutteCoxeter" || name=="Foster" || name=="Tutte12Cage" || name=="Gray");
    ofstream out("results/"+name+".bridge");
#else
    ofstream out("results/"+name+".witness");
#endif
    assert(out);
    out<<unit<<" "<<count<<" "<<all<<" "<<total<<"\n";
    int full=0,partial=0;long long cells=0;
    for(int i=0;i<int(grid.size());i++){
        auto&e=dst[i];if(e.paired==0)continue;
        cells+=e.paired;
        if(e.paired==all)++full;else ++partial;
        out<<grid[i].id<<" "<<e.repcount<<" "<<e.paired<<" "<<e.least<<" ";
        for(auto b:e.flag)out<<hex<<setw(2)<<setfill('0')<<int(b);
        out<<dec<<"\n";
    }
    out.flush();assert(out);
    cout<<"WITNESS "<<name<<" reps="<<count<<" candidates="<<total<<" full="<<full<<" partial="<<partial
        <<" cells="<<cells<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
    bool bands=argc>1&&string(argv[1])=="--bands";
    auto w=grid(bands);
    for(int i=1+int(bands);i<argc;i++)run(argv[i],w,bands);
}
