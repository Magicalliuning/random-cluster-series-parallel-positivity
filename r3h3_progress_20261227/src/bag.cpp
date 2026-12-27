// Many 4-terminal laws from one capped terminal frontier. The primary set
// is pinned. Among other vertices keep those whose final edge comes last.
// If the first extra mark would have been dropped, all still-live vertices
// after that edge are themselves in the bag. Thus max width <= max(w,|bag|).
#include "lawio.hpp"
#include <memory>
#include <random>
struct Img{int id=-1;Quad q{};};
struct Registry{
    int C[64][5]={};
    vector<Img> map4;
    vector<int> when;
    vector<bool> done;
    int tag=0;
    int rank(Quad a)const{
        sort(a.begin(),a.end());return a[0]+C[a[1]][2]+C[a[2]][3]+C[a[3]][4];
    }
    Registry(string name,const Graph&g,const vector<Rep>&reps){
        for(int i=0;i<=g.n;++i){C[i][0]=1;for(int j=1;j<=min(i,4);++j)C[i][j]=C[i-1][j-1]+C[i-1][j];}
        map4.resize(C[g.n][4]);when.resize(reps.size());done.resize(reps.size());
        ifstream f("data/"+name+".aut");
        vector<int> p(g.n);int nperm=0;
        while(f>>p[0]){
            for(int i=1;i<g.n;++i)if(!(f>>p[i]))throw runtime_error("perm");
            U seen=0;
            for(int x:p){assert(x>=0&&x<g.n);seen|=1ULL<<x;}
            assert(seen==g.all);for(auto [a,b]:g.e)assert(g.nb[p[a]]&B(p[b]));
            ++nperm;
            for(int i=0;i<int(reps.size());++i){
                Quad a=reps[i].q;for(auto&x:a)x=p[x];
                Img&r=map4[rank(a)];
                if(r.id<0)r={i,a};
                else assert(r.id==i);
            }
        }
        assert(nperm);
        vector<int> counts(reps.size());
        for(auto r:map4){assert(r.id>=0);counts[r.id]++;}
        for(int i=0;i<int(reps.size());++i)assert(counts[i]==reps[i].mult);
    }
    vector<Img> query(const vector<int>&bag){
        vector<Img> out;int n=bag.size();++tag;
        for(int a=0;a<n;++a)for(int b=0;b<a;++b)for(int c=0;c<b;++c)for(int d=0;d<c;++d){
            auto r=map4[rank({bag[a],bag[b],bag[c],bag[d]})];
            if(done[r.id]||when[r.id]==tag)continue;
            when[r.id]=tag;out.push_back(r);
        }
        return out;
    }
};
struct Cache{
    Poly total{};
    vector<unique_ptr<Poly>> pairs;
    bool ready=false;
    Cache():pairs(64*64){}
};
struct Projection{
    const DAG &D;const Packed &pk;Cache &cache;
    int shift[64]={};
    Projection(const DAG&D,const Packed&a,Cache&c):D(D),pk(a),cache(c){
        fill(shift,shift+64,-1);
        for(int i=0;i<int(D.final_live.size());i++)shift[D.final_live[i]]=i*4;
        Poly total{};
        for(int i=0;i<int(a.idx.size());++i)total[a.idx[i]]+=a.val[i];
        if(cache.ready){if(total!=cache.total)throw runtime_error("inconsistent total");}
        else{
            assert(accumulate(total.begin(),total.end(),U(0))==(1ULL<<D.layers.size()));
            cache.total=total;cache.ready=true;
        }
    }
    void add(Poly &p,int j)const{
        for(int k=pk.ptr[j];k<pk.ptr[j+1];++k)p[pk.idx[k]]+=pk.val[k];
    }
    const Poly& marginal(int a,int b){
        int u=shift[a],v=shift[b];assert(u>=0&&v>=0);
        auto&ptr=cache.pairs[64*min(a,b)+max(a,b)];
        if(!ptr){
            ptr=make_unique<Poly>();
            for(int j=0;j<int(D.final_keys.size());++j){
                U k=D.final_keys[j];
                if(!(((k>>u)^(k>>v))&15))add(*ptr,j);
            }
        }
        return *ptr;
    }
    void extract(Quad q,Law&law){
        for(int p=0;p<3;++p){
            auto [a,b,c,d]=permq(q,p);
            const Poly &A=marginal(a,b),&B=marginal(c,d);
            int u=shift[a],v=shift[b],w=shift[c],x=shift[d];
            auto&z=law[p];
            for(int j=0;j<int(D.final_keys.size());++j){
                U k=D.final_keys[j];
                if(!((((k>>u)^(k>>v))|((k>>w)^(k>>x)))&15))add(z[3],j);
            }
            for(int i=0;i<NCO;++i){
                U t=z[3][i];
                assert(A[i]>=t&&B[i]>=t&&A[i]+B[i]<=cache.total[i]+t);
                z[1][i]=A[i]-t;z[2][i]=B[i]-t;z[0][i]=cache.total[i]+t-A[i]-B[i];
            }
        }
    }
};
struct Choice{
    vector<int> bag;
    vector<Img> target;
    U extra=0;
    double value=0;
};
Choice choose(const Plan&P,Registry&R,int nBag){
    Choice ch;
    vector<int> bag(P.q.begin(),P.q.end());
    U mask=0,extra=0;
    for(int x:bag)mask|=1ULL<<x;
    int minsize=4;
    auto consider=[&](){
        auto goal=R.query(bag);
        // Larger suffixes cost additional transitions. Prefer smaller bags
        // whenever they already include all the same targets.
        double margin=1;
        switch(bag.size()){
            case 5:margin=1.003;break;
            case 6:margin=1.018;break;
            case 7:margin=1.+(P.width<10?.30:.09);break;
            case 8:margin=P.width>10?1.38:P.width==10?1.78:3.3;break;
            case 9:margin=P.width>11?2.5:6.;break;
        }
        double value=goal.size()/margin;
        if(value>ch.value)ch={bag,move(goal),extra,value};
    };
    if(int(bag.size())>=minsize)consider();
    for(auto i=P.edges.rbegin();i!=P.edges.rend();++i){
        for(int x:{i->first,i->second})if(!(mask>>x&1)){
            if(int(bag.size())>=nBag)return ch;
            extra|=1ULL<<x;mask|=1ULL<<x;bag.push_back(x);consider();
        }
    }
    return ch;
}
int main(int argc,char **argv){
    if(argc!=7){cerr<<"bag graph beam bagSize maxBatches|-1 outfile trace\n";return 2;}
    string name=argv[1];Graph g(name);if(g.n>36)return 2;
    int beam=stoi(argv[2]),nBag=stoi(argv[3]),limit=stoi(argv[4]);
    auto reps=readreps(name);
    Registry R(name,g,reps);
    Cache cache;Bin file(argv[5],"wbx");ofstream trace(argv[6]);
    long long total=0,nodes=0,work=0;int w=0,peak=0,batches=0,count=0;
    double then=clock();
    for(int id=0;id<int(reps.size());++id){
        if(R.done[id])continue;
        if(limit>=0&&batches==limit)break;
        Plan P(g,reps[id].q,beam);
        auto ch=choose(P,R,nBag);
        assert(!ch.target.empty()&&ch.target[0].id==id);
        DAG d(P,14,1300000,ch.extra);
        assert(d.width<=max(P.width,int(ch.bag.size())));
        long long wn=0;Packed pk=terminal_polynomials(d,wn);
        Projection proj(d,pk,cache);
        trace<<batches<<" "<<id<<" "<<ch.bag.size()<<" "<<ch.target.size()<<" "<<d.width<<" "<<d.peak<<" "<<d.nodes<<" "<<wn<<" "<<ch.extra;
        for(auto&im:ch.target){
            int l=im.id;assert(!R.done[l]);R.done[l]=true;
            Law Z{};proj.extract(im.q,Z);
            if(id==l){
                if(!batches){
                    cross(d,Z,0,1,name,id);cross(d,Z,.25Q,2,name,id);
                    cross(d,Z,1.Q/1000000,1000000.Q,name,id);
                }else if(batches%200==0)cross(d,Z,.5Q,3,name,id);
            }
            file.write({uint32_t(l),uint32_t(d.width),uint32_t(d.peak),uint32_t(d.nodes),uint64_t(wn)},Z);
            ++count;total+=3*reps[l].mult;trace<<" "<<l;
        }
        trace<<"\n";nodes+=d.nodes;work+=wn;w=max(w,d.width);peak=max(peak,d.peak);
        ++batches;
        if(batches%25==0||batches==1||count==int(reps.size())){
            trace.flush();if(fflush(file.f))throw runtime_error("disk");
            cout<<name<<" batch="<<batches<<" count="<<count<<"/"<<reps.size()<<" first="<<id<<" paired="<<total
                <<" width="<<w<<" peak="<<peak<<" nodes="<<nodes<<" terms="<<work<<" secs="<<(clock()-then)/CLOCKS_PER_SEC<<endl;
        }
    }
    if(count==int(reps.size()))cout<<"COMPLETED "<<name<<" "<<count<<" "<<total<<endl;
    else cout<<"PARTIAL "<<name<<" "<<count<<" "<<total<<endl;
}
