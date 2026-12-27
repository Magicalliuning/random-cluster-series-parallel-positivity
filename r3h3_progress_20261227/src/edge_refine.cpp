// Improve the sum of the sizes of the binary frontiers by insertion moves.
#include "graph.hpp"
#include <cmath>
#include <random>
struct Search{
   string name; Graph g;
   mt19937 R{682652};
   int n,at[MX],ord[MX];double t[2*MX];double score,best=1e200;
   vector<int> winner;
   Search(string nm,string file):name(nm),g(nm),n(g.n){
       ifstream inp(file);
       for(int i=0;i<n;i++){inp>>ord[i];assert(inp);at[ord[i]]=i;}
   }
   double eval(){
       int w=0;double res=0;
       for(int i=0;i<n;i++){
           int v=ord[i],j=0;
           for(int a:g.adj[v])j+=at[a]<i;
           w+=3-2*j;res+=t[w];
       }
       return res;
   }
   void move(int a,int b){
       int v=ord[a],j=0;
       if(a<b){
           for(int i=a;i<b;i++){ord[i]=ord[i+1];at[ord[i]]=i;}
       }else{
           for(int i=a;i>b;i--){ord[i]=ord[i-1];at[ord[i]]=i;}
       }
       ord[b]=v;at[v]=b;
   }
   void save(){
       if(score>=best)return;
       best=score;winner.assign(ord,ord+n);
   }
   void run(int tries,int steps){
       for(int i=0;i<2*MX;i++)t[i]=pow(2.65,i);
       score=eval();save();
       for(int tryid=0;tryid<tries;tryid++){
           if(tryid%3!=1)copy(winner.begin(),winner.end(),ord);
           else shuffle(ord,ord+n,R);
           for(int i=0;i<n;i++)at[ord[i]]=i;
           score=eval();
           double temp=(tryid==0?.087:tryid%3==1?.24:.14);
           const double step=pow(0.00005/temp,1./steps);
           for(int iter=0;iter<steps;iter++,temp*=step){
               int a=R()%n,b=R()%n;
               if(R()%3==0)b=at[g.adj[ord[a]][R()%3]];
               if(R()%4==0)b=clamp(a+int(R()%11)-5,0,n-1);
               if(a==b)continue;
               move(a,b);double y=eval();
               if(y<=score||log(y/score)<-temp*log((R()+1.)/4294967297.)){
                   score=y;save();
               }else move(b,a);
           }
           copy(winner.begin(),winner.end(),ord);
           for(int i=0;i<n;i++)at[ord[i]]=i;
           int w=0,peak=0;double work=0;
           for(int i=0;i<n;i++){
               int v=ord[i];w+=3;
               for(int a:g.adj[v])w-=2*(at[a]<i);
               peak=max(w,peak);work+=ldexp(1.,w);
           }
           ofstream out("check/"+name+".refined.order");
           for(auto v:winner)out<<v<<"\n";
           cout<<"REFINE "<<name<<" cycle="<<tryid<<" peak="<<peak<<" work="<<work<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
       }
   }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    Search S(argv[1],argv[2]);S.run(stoi(argv[3]),stoi(argv[4]));
}
