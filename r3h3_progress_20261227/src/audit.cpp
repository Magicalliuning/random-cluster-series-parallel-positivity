// Independent orbit coverage using a base-n index instead of the combinadic.
#include "lawio.hpp"
#include <sstream>
void audit(string name){
    Graph g(name);int n=g.n;
    vector<Rep> R=readreps(name);
    ifstream in("data/"+name+".aut");vector<vector<int>> perms;
    vector<int> p(n);set<vector<int>> unique;
    while(in>>p[0]){
        for(int i=1;i<n;i++){in>>p[i];assert(in);}
        Bits s=0;for(int a:p){assert(0<=a&&a<n);s|=B(a);}
        assert(s==g.all&&unique.insert(p).second);
        for(auto [a,b]:g.e)assert(g.nb[p[a]]&B(p[b]));
        perms.push_back(p);
    }
    vector<bool> seen(n*n*n*n);
    uint64_t n4=0,anti=0;
    auto rank=[n](const Quad&q){return ((q[0]*n+q[1])*n+q[2])*n+q[3];};
    for(auto&r:R){
        vector<int> list;
        for(auto&p:perms){
            auto [a,b,c,d]=r.q;Quad x={p[a],p[b],p[c],p[d]};
            sort(x.begin(),x.end());list.push_back(rank(x));
        }
        sort(list.begin(),list.end());
        list.erase(std::unique(list.begin(),list.end()),list.end());
        assert(int(list.size())==r.mult);
        for(int i:list){assert(!seen[i]);seen[i]=true;}
        n4+=r.mult;
    }
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c)for(int d=c+1;d<n;++d){
        Quad x={a,b,c,d};assert(seen[rank(x)]);
        for(int i=0;i<3;++i){
            auto [u,v,r,s]=permq(x,i);
            anti+=g.d[u][v]==g.diam&&g.d[r][s]==g.diam;
        }
    }
    assert(n4==uint64_t(n)*(n-1)*(n-2)*(n-3)/24);
    cout<<"COVER "<<name<<" n="<<n<<" g="<<g.girth<<" perms="<<perms.size()<<" reps="<<R.size()<<" paired="<<3*n4<<" antipodal="<<anti<<endl;
}
void plans(string name,int focus,int width){
    Graph g(name);auto r=readreps(name);
    int want=focus;int beam=96;
    if(width>0){
        bool found=false;
        for(int z:{1,2,3,5,8,13,21,34,55,89,144,256}){
            for(int i=0;i<min(200,int(r.size()));i++){
                Plan p(g,r[i].q,z);
                if(p.width==width){want=i;beam=z;found=true;break;}
            }
            if(found)break;
        }
        if(!found){cout<<name<<" width="<<width<<" not selected\n";return;}
    }
    Plan p(g,r[want].q,beam);
    DAG dag(p,14,1300000);
    long long work=0;
    Law z{};
    polynomial(dag,z,work);
    Bin f("laws/"+name+".bin","rb");Meta meta{};Law saved{};
    while(true){if(!f.read(meta,saved))throw runtime_error("missing law");if(int(meta.id)==want)break;}
    assert(saved==z);
    cross(dag,z,.25Q,2.Q,name,want);
    string path="results/"+name+"."+to_string(want)+"_w"+to_string(p.width)+".order";
    ofstream out(path);
    for(auto [a,b]:p.edges)out<<a<<" "<<b<<"\n";
    cout<<"WIDTH "<<name<<" id="<<want<<" width="<<p.width<<" beam="<<beam<<" nodes="<<dag.nodes<<" peak="<<dag.peak
        <<" terms="<<work<<" exact_equal=1 order="<<path<<endl;
}
int main(int argc,char**argv){
    if(argc<3)return 2;
    string m=argv[1];
    if(m=="orbits"){for(int i=2;i<argc;i++)audit(argv[i]);}
    else if(m=="plan"){
        if(argc!=5)return 2;
        plans(argv[2],stoi(argv[3]),stoi(argv[4]));
    }else return 2;
}
