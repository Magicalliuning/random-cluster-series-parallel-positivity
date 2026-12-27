#include "lawio.hpp"
#include <chrono>
#include <csignal>
int main(int argc,char**argv){
    if(argc!=7){cerr<<"usage: laws <graph> <beam> <first> <end|-1> <step> <out.bin>\n";return 2;}
    string name=argv[1];Graph g(name);
    if(g.n>36)throw runtime_error("integer cap n=36");
    int beam=stoi(argv[2]),first=stoi(argv[3]),limit=stoi(argv[4]),step=stoi(argv[5]);
    auto reps=readreps(name);
    if(limit<0||limit>int(reps.size()))limit=reps.size();
    if(first<0||first>=limit||step<1)throw runtime_error("range");
    Bin file(argv[6],"wbx");
    long long total=0,nodes=0,work=0;int w=0,peak=0;
    double then=clock();int count=0;
    for(int id=first;id<limit;id+=step){
        auto &rep=reps[id];
        Plan P(g,rep.q,beam);DAG d(P);
        Law Z{};long long wn=0;polynomial(d,Z,wn);
        if(id==first){
            cross(d,Z,0.Q,1.Q,name,id);cross(d,Z,.25Q,2.Q,name,id);
            cross(d,Z,1.Q/1000000,1000000.Q,name,id);
        }else if((id-first)%(500*step)==0)cross(d,Z,0.5Q,3.Q,name,id);
        file.write({uint32_t(id),uint32_t(d.width),uint32_t(d.peak),uint32_t(d.nodes),uint64_t(wn)},Z);
        total+=3*rep.mult;nodes+=d.nodes;work+=wn;w=max(w,d.width);peak=max(peak,d.peak);
        ++count;
        if(count%50==0||count==1||id+step>=limit){
            if(fflush(file.f))throw runtime_error("disk");
            cout<<name<<" first="<<first<<" end="<<limit<<" step="<<step<<" count="<<count<<" last="<<id<<" paired="<<total
                <<" width="<<w<<" peak="<<peak<<" nodes="<<nodes<<" terms="<<work<<" secs="<<(clock()-then)/CLOCKS_PER_SEC<<endl;
        }
    }
    cout<<"COMPLETED "<<name<<" "<<count<<" "<<total<<endl;
}
