// Verify every absent edge from each explicitly successful L1 prefix.
// A hit of even a fingerprint among absent edges is a failure.
#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=unsigned;
using H=unsigned short;
using L=unsigned long long;
void check(bool v,const char* s){if(!v){fprintf(stderr,"STOP %s\n",s);exit(1);}}
struct State{int level;vector<H> v;};
vector<State> good(1);
int used[4096],stamp,visited;
bool compareGate(const vector<H>& p,vector<H>& q,int a,int b){
    q.clear();++stamp;
    int f=0,x=1<<a,y=1<<b;
    for(int w:p){
        if((w&(x|y))==x){w^=x|y;f|=1;}
        else if((w&(x|y))==y)f|=2;
        if(used[w]!=stamp){q.push_back(H(w));used[w]=stamp;}
    }
    return f==3;
}
void parse(FILE* f,const vector<H>& x,int d){
    check(d<=25&&++visited<=400000,"tree bound");
    vector<H> y;
    for(;;){
        int t=getc(f);
        if(t==255){good.push_back({d,x});return;}
        if(t==0)return;
        int a=t/16,b=t%16;
        check(t>0&&a<b&&b<12&&compareGate(x,y,a,b),"explicit gate");
        parse(f,y,d+1);
    }
}
U scatter(U x){
    x=(x^(x>>16))*0x7feb352dU;
    x=(x^(x>>15))*0x846ca68bU;
    return x^(x>>16);
}
vector<L> keys[27];
bool prefilter[1<<24];
L hashword[4096];
L key(const vector<H>& row,int d,bool insert){
    int cnt[12]={},ord[12],map[12];U salt[12],extra[12]={};
    for(int w:row)for(;w;w&=w-1)cnt[__builtin_ctz(w)]++;
    U h=d;
    for(int i=0;i<12;i++){salt[i]=scatter(cnt[i]+173);h+=salt[i];ord[i]=i;}
    U fast=scatter(h)&((1<<24)-1);
    if(insert)prefilter[fast]=true;
    if(!prefilter[fast])return 0;
    for(int w:row){
        U s=0;for(int t=w;t;t&=t-1)s+=salt[__builtin_ctz(t)];s=scatter(s);
        for(;w;w&=w-1)extra[__builtin_ctz(w)]+=s;
    }
    sort(ord,ord+12,[&](int a,int b){
        if(cnt[a]!=cnt[b])return cnt[a]<cnt[b];
        if(extra[a]!=extra[b])return extra[a]<extra[b];
        return a<b;
    });
    for(int j=0;j<12;j++)map[ord[j]]=1<<j;
    L r=0;for(int w:row){int z=0;for(;w;w&=w-1)z+=map[__builtin_ctz(w)];r+=hashword[z];}
    return r|1;
}
int main(int argc,char**argv){
    check(argc==3,"arguments");
    FILE*f=fopen(argv[1],"rb");check(f,"certificate");for(int y:{84,49,52,1,12,5,26})check(getc(f)==y,"header");
    vector<H> start;
    for(int w=0;w<4096;w++){
        if(__builtin_popcount(w)==5)start.push_back(w);
        hashword[w]=(L(scatter(3333+w))<<32)|scatter(13331+w);
    }
    good[0]={26,{start.back()}};
    parse(f,start,0);
    check(getc(f)==EOF&&feof(f)&&!ferror(f)&&!fclose(f)&&good.size()==153321,"tree size");
    for(const auto& x:good)keys[x.level].push_back(key(x.v,x.level,true));
    for(auto& z:keys)sort(z.begin(),z.end());
    f=fopen(argv[2],"rb");check(f,"graph");
    int n,k,m,r;check(fscanf(f,"%d%d%d%d",&n,&k,&m,&r)==4&&n==12&&k==5&&m==26&&r==153320,"graph dimensions");
    vector<array<bool,66>> live(good.size());
    int count=0;
    while(true){
        int a,b,u,v;int t=fscanf(f,"%d%d%d%d",&u,&v,&a,&b);
        if(t==EOF)break;
        check(t==4&&0<=v&&v<u&&u<=r&&0<=a&&a<b&&b<12,"edge");
        int p[12],seen=0;
        for(auto& z:p){check(fscanf(f,"%d",&z)==1&&0<=z&&z<12,"image");seen|=1<<z;z=1<<z;}
        check(seen==4095&&good[v].level==good[u].level+1,"permutation");
        int at=b*(b-1)/2+a;check(!live[u][at],"duplicate");live[u][at]=true;count++;
        vector<H> y;check(compareGate(good[u].v,y,a,b)&&y.size()==good[v].v.size(),"endpoint");
        ++stamp;for(int z:good[v].v)used[z]=stamp;
        for(int z:y){int w=0;for(;z;z&=z-1)w+=p[__builtin_ctz(z)];check(used[w]==stamp,"explicit child");}
    }
    check(feof(f)&&!ferror(f)&&!fclose(f),"file");
    int inactive=0,rejected=0;
    vector<H> y;
    for(int u=1;u<=r;u++){
        const auto& s=good[u];
        if(!(u%1024))check(clock()<300.*CLOCKS_PER_SEC,"time");
        for(int b=1;b<12;b++)for(int a=0;a<b;a++)if(!live[u][b*(b-1)/2+a]){
            if(!compareGate(s.v,y,a,b)){inactive++;continue;}
            int d=s.level+1;check(y.size()!=1,"missing singleton");
            L h=key(y,d,false);
            check(!binary_search(keys[d].begin(),keys[d].end(),h),"missing edge or fingerprint collision");
            rejected++;
        }
    }
    check(count+inactive+rejected==66*r,"total");
    printf("VERIFIED tree_nodes=%d retained=%d pairs=%d live=%d inactive=%d absent_active=%d seconds=%.3f\n",visited,r,66*r,count,inactive,rejected,double(clock())/CLOCKS_PER_SEC);
}
