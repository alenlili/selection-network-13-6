#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using S=uint16_t;
using B=uint8_t;
constexpr int N=11,R=462;
void need(bool ok,const char* why){if(!ok){fprintf(stderr,"REJECT %s\n",why);exit(2);}}
int n,k,m,limit,seconds,rows,treeNodes,expected,words;
int nodes,arcCount,attempts,skips,steps;
int code[2048],masks[R],live,profileCount;
clock_t started;
void bound(){
    if(nodes>limit||double(clock()-started)/CLOCKS_PER_SEC>seconds){
        fprintf(stderr,"LIMIT nodes=%d live=%d edges=%d\n",nodes,live,arcCount);
        exit(10);
    }
}
U mix(U x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
struct Profile{S c[N+1];};
vector<Profile> table;
U cells;
struct Mat{
    S v[R],c[N];
    int size;
    bool profile(int d,bool insert)const{
        Profile p={};
        p.c[0]=S(size+(d<<9));
        for(int i=0;i<n;i++){
            int j=i+1;
            while(j>1&&p.c[j-1]>c[i]){p.c[j]=p.c[j-1];--j;}
            p.c[j]=c[i];
        }
        U h=p.c[0];for(int i=1;i<=n;i++)h=(h*65539u)^p.c[i];
        U j=mix(h)&(cells-1);
        while(table[j].c[0]){
            if(memcmp(&p,&table[j],sizeof p)==0)return true;
            j=(j+1)&(cells-1);
        }
        if(insert){table[j]=p;profileCount++;need(profileCount<=expected,"profile table");}
        return false;
    }
    // q is a raw-bitset membership dictionary on this parent's images.
    void mark(bool*q)const{for(int t=0;t<size;++t)q[v[t]]=true;}
    void step(Mat&y,int i,int j,const bool*q)const{
        int a=1<<i,b=1<<j,ab=a|b;
        y.size=0;memcpy(y.c,c,sizeof c);
        for(int t=0;t<size;t++){
            int z=v[t];
            if((z&ab)==a){
                if(q[z^ab]){
                    for(int w=z;w;w&=w-1)--y.c[__builtin_ctz(w)];
                    continue;
                }
                --y.c[i];++y.c[j];z^=ab;
            }
            y.v[y.size++]=S(z);
        }
    }
};
struct Edge{int child;B a,b,p[N];};
FILE *graph,*side;
char* dec(char*p,int x){
    char t[12];int l=0;do{t[l++]=char('0'+x%10);x/=10;}while(x);
    while(l)*p++=t[--l];
    return p;
}
void emit(int id,const Edge*e,int z){
    char buf[4096];char*p=buf;
    for(int h=0;h<z;++h){
        p=dec(p,id);*p++=' ';p=dec(p,e[h].child);
        *p++=' ';p=dec(p,e[h].a);*p++=' ';p=dec(p,e[h].b);
        for(int i=0;i<n;i++){*p++=' ';p=dec(p,e[h].p[i]);}
        *p++='\n';arcCount++;
    }
    need(fwrite(buf,1,p-buf,graph)==size_t(p-buf),"edge write");
}
