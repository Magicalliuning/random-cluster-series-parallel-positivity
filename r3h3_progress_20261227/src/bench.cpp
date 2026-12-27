#include "frontier.hpp"
int main(int argc,char**argv){
    int beam=stoi(argv[1]);int reps=stoi(argv[2]);
    for(int i=3;i<argc;++i){
        string nm=argv[i];Graph g(nm);auto Q=readreps(nm);
        for(int j=0;j<reps&&j<int(Q.size());j++){
            auto r=Q[j];auto t0=clock();Plan P(g,r.q,beam);auto t1=clock();
            cout<<nm<<" "<<j<<" w="<<P.width<<" plan="<<double(t1-t0)/CLOCKS_PER_SEC<<flush;
            if(P.width>13){cout<<" over"<<endl;continue;}
            try{
                DAG d(P,13,400000);auto t2=clock();
                cout<<" nodes="<<d.nodes<<" peak="<<d.peak<<" hash="<<double(t2-t1)/CLOCKS_PER_SEC<<flush;
                if(g.n<=36){
                    long long work=0;Law Z{};polynomial(d,Z,work);
                    cout<<" coeff="<<work<<" poly="<<double(clock()-t2)/CLOCKS_PER_SEC;
                }
                auto t3=clock();auto M=d.direct(0.5Q,1.Q);
                Real A=accumulate(M[0].begin(),M[0].end(),Real(0));
                cout<<" direct="<<double(clock()-t3)/CLOCKS_PER_SEC<<" Z="<<setprecision(14)<<double(A)<<endl;
            }catch(exception &e){cout<<" "<<e.what()<<endl;}
        }
    }
}
