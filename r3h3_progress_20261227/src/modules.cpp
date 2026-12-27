// Remove one or two disjoint module edges after pinning all their ends.
// Store the full joint terminal partition, not just pair marginals.
#include "frontier.hpp"
void go(string name){
    Graph g(name);
    auto e=g.e.front();auto [x,y]=e;
    auto f=*find_if(g.e.begin(),g.e.end(),[=](auto z){auto [a,b]=z;return a!=x&&a!=y&&b!=x&&b!=y;});
    Quad ports={x,y,f.first,f.second};
    for(int r=1;r<=2;r++){
        Plan p(g,ports,96);
        p.edges.erase(remove_if(p.edges.begin(),p.edges.end(),[=](auto z){return z==e||(r==2&&z==f);}),p.edges.end());
        assert(int(p.edges.size())==g.m-r);
        DAG d(p);long long work=0;auto a=terminal_polynomials(d,work);
        ofstream out("results/"+name+".module"+to_string(r));
        for(int j=0;j<2*r;j++)out<<ports[j]<<" ";
        out<<"\n";U total=0;
        vector<Poly> law(256);
        for(int j=0;j<int(d.final_keys.size());j++){
            U key=d.final_keys[j];int mask=0,tab[16]={},next=0;
            for(int h=0;h<2*r;h++){
                int index=find(d.final_live.begin(),d.final_live.end(),ports[h])-d.final_live.begin();
                assert(index<4);
                int s=(key>>(index*4))&15;if(!tab[s])tab[s]=++next;
                mask|=(tab[s]-1)<<(2*h);
            }
            for(int k=a.ptr[j];k<a.ptr[j+1];k++)law[mask][a.idx[k]]+=a.val[k];
        }
        int count=0;
        for(int j=0;j<256;j++){
            bool nz=false;
            for(int i=0;i<NCO;i++)if(law[j][i]){
                nz=true;total+=law[j][i];
                out<<j<<" "<<(i%64)<<" "<<(i/64)<<" "<<law[j][i]<<"\n";
            }
            count+=nz;
        }
        for(int k=0;k<=g.m-r;k++){
            U v=0;for(auto&L:law)for(int h=0;h<20;h++)v+=L[k+64*h];
            U c=1;for(int i=1;i<=k;i++)c=c*(g.m-r-i+1)/i;
            assert(v==c);
        }
        assert(total==(1ULL<<(g.m-r)));
        cout<<name<<" r="<<r<<" width="<<d.width<<" peak="<<d.peak<<" partitions="<<count<<" total="<<total<<endl;
    }
}
int main(){go("Heawood");go("TutteCoxeter");}
