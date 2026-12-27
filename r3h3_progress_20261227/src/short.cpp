// Exact Taylor coefficients in p=t/(1+t) and t below the girth.
// All path pairs are enumerated, without a geodesic restriction.
#include "graph.hpp"
struct Walk{array<uint64_t,3> E{};int len=0;};
__int128_t C[400][15];
struct Paths{
    const Graph&g;
    vector<Walk> A[MX][MX];
    int ix[MX][MX]={};
    Paths(const Graph&g):g(g){
        assert(g.girth<=14&&g.m<=192);
        int k=0;for(auto [i,j]:g.e)ix[i][j]=ix[j][i]=k++;
        for(int i=0;i<g.n;i++)search(i,i,B(i),Walk{});
    }
    void search(int r,int v,Bits s,Walk p){
        if(r<v)A[r][v].push_back(p);
        if(p.len+1==g.girth)return;
        for(int t:g.adj[v])if(!(s&B(t))){
            Walk a=p;int j=ix[t][v];a.E[j/64]|=uint64_t(1)<<(j%64);++a.len;
            search(r,t,s|B(t),a);
        }
    }
    const vector<Walk>& get(int a,int b){return A[min(a,b)][max(a,b)];}
    void run(string name){
        ofstream out("results/"+name+".short");
        ifstream low("results/"+name+".low");
        int h=g.girth;int64_t paired=0,below=0,neg=0,pos=0,zero=0,overlap=0,first=0;
        int64_t neg1=0,pos1=0,zero1=0,canonical=0;
        for(auto r:readreps(name))for(int id=0;id<3;id++){
            auto q=permq(r.q,id);auto[a,b,c,d]=q;
            Quad Q;int m,D,L,T,sh,ov,gcnt;
            low>>Q[0]>>Q[1]>>Q[2]>>Q[3]>>m>>D>>L>>T>>sh>>ov>>gcnt;
            assert(low&&Q==q&&m==r.mult);
            int64_t p[15]={},t[15]={},det[15]={};
            for(auto&x:get(a,b))for(auto&y:get(c,d)){
                int common=0;for(int k=0;k<3;k++)common+=popcount(x.E[k]&y.E[k]);
                if(!common)continue;
                int j=x.len+y.len;
                if(j-common<h)p[j-common]++;
                if(j<h)p[j]--;
            }
            for(int j=1;j<h;j++){
                __int128_t f=0,y=0;
                for(int k=1;k<=j;k++)f+=p[k]*C[j-1][k-1]*((j-k)%2?-1:1);
                assert(-INT64_MAX<=f&&f<=INT64_MAX);t[j]=f;
                for(int k=1;k<=j;k++)y+=t[k]*C[2*g.m][j-k];
                assert(0<=y&&y<=INT64_MAX);det[j]=y;
                if(j<L)assert(!p[j]&&!t[j]&&!det[j]);
                if(j==L)assert(p[j]==T&&t[j]==T&&det[j]==T);
                assert(det[j]>=0);
            }
            // Every length-three path with the middle edge shared gives
            // Cov=t^3-4t^4+O(t^5). Test this for all such terminal sets.
            if(D==4&&L==3&&g.d[a][b]==2&&g.d[c][d]==2&&sh){
                assert(t[3]==1&&t[4]==-4&&det[4]==2*g.m-4);
                canonical+=m;
            }
            for(int x:q)out<<x<<" ";
            out<<m<<" "<<D<<" "<<L<<" "<<h;
            for(int j=1;j<h;j++)out<<" "<<p[j];
            for(int j=1;j<h;j++)out<<" "<<t[j];
            for(int j=1;j<h;j++)out<<" "<<det[j];
            out<<"\n";
            paired+=m;first+=m*(L<h);
            if(D<h){
                below+=m;neg+=m*(t[D]<0);pos+=m*(t[D]>0);zero+=m*(t[D]==0);
                if(t[D]<0){assert(L<D);overlap+=m*(sh>0);}
            }
            if(L+1<h){
                neg1+=m*(t[L+1]<0);pos1+=m*(t[L+1]>0);zero1+=m*(t[L+1]==0);
            }
        }
        assert(neg+pos+zero==below&&canonical==6*g.n);
        cout<<name<<" paired="<<paired<<" L_below="<<first<<" d_below="<<below
            <<" td_neg="<<neg<<" td_zero="<<zero<<" td_pos="<<pos<<" td_neg_geo="<<overlap
            <<" tnext_neg="<<neg1<<" tnext_zero="<<zero1<<" tnext_pos="<<pos1
            <<" canonical="<<canonical<<endl;
    }
};
int main(int argc,char**argv){
    for(int i=0;i<400;i++){C[i][0]=1;for(int j=1;j<15&&j<=i;j++){
        C[i][j]=C[i-1][j]+C[i-1][j-1];
    }}
    for(int i=1;i<argc;i++){Graph g(argv[i]);Paths P(g);P.run(argv[i]);}
}
