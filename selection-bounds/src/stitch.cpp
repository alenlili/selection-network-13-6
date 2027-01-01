#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using Count=long long;
constexpr int n=15, full=(1<<n)-1, M=5005;
struct Gate{
    int a,b;
    int operator()(int x)const{
        return (x>>a&1)&&!(x>>b&1)? x^(1<<a)^(1<<b):x;
    }
};
Gate net[36];
int d,limit,mode,lo,hi,taken,term[n],raw[M],start,stop;
Clock::time_point beginTime;
string name;
int suffixL[n],suffixH[n],allowed[n],to[n],orderS[n],twin[n];
bool good[1<<n],fresh[n],seen[1<<n],joined;
Count zeroes,matchOK,joins,checks,nodes;
int countY,row[M][6];
double elapsed(){return chrono::duration<double>(Clock::now()-beginTime).count();}
void status(const char* label){
    cout<<label<<" cut="<<d<<" mode="<<mode<<" from="<<lo<<" to="<<hi<<" last="<<stop
        <<" touched="<<taken<<" zero="<<zeroes<<" match="<<matchOK<<" joins="<<joins
        <<" tests="<<checks<<" nodes="<<nodes<<" s="<<elapsed()<<endl;
}
void bound(){
    if(elapsed()>limit){status("LIMIT");exit(3);}
}
void prep(){
    int mask=0;
    for(int i=d;i<36;i++){
        int a=net[i].a,b=net[i].b;
        if(!(mask&((1<<a)|(1<<b))))twin[max(a,b)]=1<<min(a,b);
        mask|=(1<<a)|(1<<b);
        term[a]=0;term[b]=1;
    }
    assert(mask==(full^(1<<14)));
    int out=0;
    for(int i=0;i<n;i++){
        out|=term[i]<<i;
        int l=i,h=i;
        for(int j=d;j<36;j++){
            int a=net[j].a,b=net[j].b;
            if(a==l||b==l){l=a;suffixL[i]++;}
            if(a==h||b==h){h=b;suffixH[i]++;}
        }
    }
    assert(out==63);
    int m=0,k=0;
    for(int x=0;x<=full;x++)if(__builtin_popcount(x)==6){
        raw[m++]=x;
        int y=x;
        for(int i=d;i<36;i++)y=net[i](y);
        if(y==out){assert(!(x>>14));good[x]=1;k++;}
    }
    assert(m==M);
    cout<<"suffix="<<36-d<<" terminal-mask="<<out<<" accepts="<<k<<endl;
}
void dfs(int j,int left){
    if(++nodes%1048576==0)bound();
    if(!left){
        ++joins;
        if(!joined){joined=true;++matchOK;}
        for(int r=0;r<countY;r++){
            const int *p=row[r];++checks;
            int x=to[p[0]]|to[p[1]]|to[p[2]]|to[p[3]]|to[p[4]]|to[p[5]];
            if(!good[x])return;
        }
        cout<<"WITNESS "<<name;
        for(int t:to)cout<<" "<<__builtin_ctz(t);
        cout<<endl;status("FOUND");exit(2);
    }
    int u=orderS[j],opts=allowed[u]&left;
    // Fresh columns have identical domains and are consecutive in our order.
    if((mode&1)&&j&&fresh[u]&&fresh[orderS[j-1]])opts&=~(2*to[orderS[j-1]]-1);
    for(;opts;opts&=opts-1){
        int t=__builtin_ctz(opts);
        if((mode&2)&&(left&twin[t]))continue;
        to[u]=1<<t;
        dfs(j+1,left^to[u]);
    }
}
void solve(int k){
    int a[n]={},b[n]={};fill(fresh,fresh+n,true);
    vector<Gate> p;
    assert(name.size()==size_t(2*d));
    for(int j=0;j<d;j++){
        int x,y;assert(sscanf(name.c_str()+2*j,"%1x%1x",&x,&y)==2);
        assert(x<n&&y<n&&x!=y);
        p.push_back({x,y});
        a[x]=max(a[x],a[y])+1;a[y]=-99;
        b[y]=max(b[x],b[y])+1;b[x]=-99;
        fresh[x]=fresh[y]=false;
    }
    int z=0;countY=0;
    for(int x:raw){
        for(auto g:p)x=g(x);
        z|=x;
        if(seen[x])continue;
        seen[x]=1;
        int j=0;
        for(int y=x;y;y&=y-1)row[countY][j++]=__builtin_ctz(y);
        assert(j==6);countY++;
    }
    fill(seen,seen+(1<<n),false);
    assert(countY==k);
    if(z==full)return;
    ++zeroes;
    for(int i=0;i<n;i++){
        allowed[i]=0;orderS[i]=i;
        for(int t=0;t<n;t++)if(((z>>i&1)==0)==(t==14)&&
            a[i]+suffixL[t]<=3&&b[i]+suffixH[t]<=3)allowed[i]|=1<<t;
        if(!allowed[i])return;
    }
    sort(orderS,orderS+n,[&](int i,int j){
        int u=__builtin_popcount(allowed[i]),v=__builtin_popcount(allowed[j]);
        if(u!=v)return u<v;
        if(fresh[i]!=fresh[j])return fresh[i]<fresh[j];
        return i<j;
    });
    joined=false;dfs(0,full);
}
int main(int argc,char**argv){
    if(argc!=8)return 1;
    ifstream f(argv[1]),g(argv[2]);
    d=atoi(argv[3]);mode=atoi(argv[4]);lo=atoi(argv[5]);hi=atoi(argv[6]);limit=atoi(argv[7]);
    assert(f&&g&&0<d&&d<36&&mode>=0&&mode<=3&&lo>=1&&hi>=lo&&limit>=1);
    for(auto &e:net){
        char c;f>>e.a>>c>>e.b;
        assert(f&&c==':'&&e.a!=e.b&&min(e.a,e.b)>=0&&max(e.a,e.b)<n);
    }
    beginTime=Clock::now();prep();
    int k;
    for(int i=1;i<=hi;i++){
        g>>name>>k;assert(g);
        if(i<lo)continue;
        taken++;solve(k);stop=i;
        if(!(i%128))bound();
    }
    assert(taken==hi-lo+1);
    status("EXHAUSTED");
}
