#pragma once
#include "frontier.hpp"
#include <cstdio>
#include <cerrno>
inline string qstr(Real x,int prec=19){
    char b[160];quadmath_snprintf(b,sizeof b,"%.*Qe",prec,x);return string(b);
}
struct Meta{
    uint32_t id,width,peak,nodes;
    uint64_t work;
};
struct Bin{
    FILE *f;
    vector<int> positions;
    Poly total{};
    Bin(string path,const char*mode){
        f=fopen(path.c_str(),mode);
        if(!f)throw runtime_error("opening "+path+" failed, errno="+to_string(errno));
    }
    ~Bin(){fclose(f);}
    void init(){
        for(int i=0;i<NCO;++i)if(total[i])positions.push_back(i);
    }
    void write(const Meta&m,const Law&Z){
        if(positions.empty()){
            for(auto&p:Z[0])for(int i=0;i<NCO;++i)total[i]+=p[i];
            if(fwrite(&total,sizeof(total),1,f)!=1)throw runtime_error("write header");
            init();
        }
        for(int j=0;j<3;++j)for(int i=0;i<NCO;++i)
            assert(Z[j][0][i]+Z[j][1][i]+Z[j][2][i]+Z[j][3][i]==total[i]);
        if(fwrite(&m,sizeof(m),1,f)!=1)throw runtime_error("write metadata");
        for(auto&pair:Z)for(int j=1;j<=3;j++)for(int i:positions){
            U v=pair[j][i];
            while(v>=128){putc_unlocked((v&127)|128,f);v>>=7;}
            putc_unlocked(v,f);
        }
        if(ferror(f))throw runtime_error("write data");
    }
    bool read(Meta&m,Law&Z){
        if(positions.empty()){
            if(fread(&total,sizeof(total),1,f)!=1)throw runtime_error("header missing");
            init();
        }
        size_t nr=fread(&m,1,sizeof(m),f);
        if(nr==0&&feof(f))return false;
        if(nr!=sizeof(m))throw runtime_error("partial metadata");
        for(auto&pair:Z){
            pair[0]=total;
            for(int j=1;j<=3;j++)for(int i:positions){
                int a;U v=0;int bits=0;
                do{
                    a=getc_unlocked(f);if(a<0||bits>56)throw runtime_error("EOF or corrupt");
                    v|=U(a&127)<<bits;bits+=7;
                }while(a&128);
                assert(v<=pair[0][i]);pair[j][i]=v;pair[0][i]-=v;
            }
        }
        return true;
    }
};
inline Real eval(const Poly&p,Real q,Real t){
    Real r=0;
    for(int h=19;h>=0;--h){
        Real x=0;for(int k=54;k>=0;--k)x=x*t+p[64*h+k];r=r*q+x;
    }
    return r;
}
inline void cross(const DAG&D,const Law&Z,Real q,Real t,string name,int id){
    auto X=D.direct(q,t);
    Real err=0;
    for(int j=0;j<3;++j){
        for(int c=0;c<4;++c){
            Real y=eval(Z[j][c],q,t);
            err=max(err,fabsq(X[j][c]-y)/(y?y:1.Q));
        }
        Real delta=X[j][0]*X[j][3]-X[j][1]*X[j][2];
        if(delta<0){
            cerr<<"ALERT "<<name<<" "<<id<<" "<<j<<" "<<qstr(q,33)<<" "<<qstr(t,33)<<" "<<qstr(delta,33)<<endl;
            exit(42);
        }
    }
    if(err>=1.e-26Q)throw runtime_error("crosscheck "+qstr(err));
    cout<<"direct "<<name<<" "<<id<<" q="<<qstr(q,3)<<" t="<<qstr(t,3)<<" max_rel_err="<<qstr(err,4)<<endl;
}
