// Direct fixed-count replay, using the already audited high graph as coverage premise.
#include <array>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <cstring>
#include <utility>
using namespace std;
using U=unsigned long long;
using B=uint8_t;
using Perm=array<B,13>;
using Net=vector<pair<int,int>>;
const int n=13; int root;
void need(bool p,const char* why){if(!p){fprintf(stderr,"FAILED %s\n",why);exit(2);}}
void limit(){need(clock()<600.*CLOCKS_PER_SEC,"timeout");}
struct Arc{
    int a,b,v;
    Perm p;
    int at(int x)const{return p[x];}
    int to()const{return v;}
};
struct Image{
    U row[128]={};
    void mark(int x){row[x>>6]|=1ULL<<(x&63);}
    int list(int *buf)const{
        int c=0;
        for(int j=0;j<128;j++)for(U q=row[j];q;q&=q-1)buf[c++]=64*j+__builtin_ctzll(q);
        return c;
    }
    bool operator==(const Image& o)const{return !memcmp(row,o.row,sizeof row);}
};
vector<Arc> E;

Image image(const Net& net){
    Image ans;
    for(int x=0;x<8192;x++)if(__builtin_popcount(x)==6){
        int y=x;
        for(auto gate:net){
            int a=1<<gate.first,b=1<<gate.second;
            if((y&(a|b))==a)y^=a|b;
        }
        ans.mark(y);
    }
    return ans;
}
int renameBits(int z,const Perm& p){
    int y=0;
    for(;z;z&=z-1)y|=1<<p[__builtin_ctz(z)];
    return y;
}

#include "body.inc"
struct Sum{
    U lo=0;
    int64_t hi=0;
    void add(U x,bool positive){
        if(positive){lo+=x;hi+=lo<x;}
        else {hi-=lo<x;lo-=x;}
        need(hi<1000000000&&hi>-1000000000,"accumulator limit");
    }
    U narrow()const{need(!hi,"non-root count out of range");return lo;}
};
vector<U> trivial;
Perm idperm;
U marks,miss,hits;
constexpr int slots=1<<20;
struct Cell{U code,count;};
vector<Cell> table;
U fixed(int,const Perm&);
U code(int u,const Perm& s){
    U val=u;
    // 19 + 11*4 + 1. Order of last two images fixes both.
    for(int i=0;i<n-2;i++)val=(val<<4)|s[i]; val=(val<<1)|(s[n-2]>s[n-1]);
    return val;
}
int transport(const Arc& e,int mask){
    int result=0;
    for(;mask;mask&=mask-1)result|=1<<e.at(__builtin_ctz(mask));
    return result;
}
void idmark(int u,int keep,bool plus,Sum& total){
    keep&=active[u];
    if(!(keep&(keep-1)))return;
    for(unsigned h=from[u];h<from[u+1];h++){
        const Arc& e=E[h];
        int both=(1<<e.a)|(1<<e.b);
        if((keep&both)!=both)continue;
        if(!(++marks%1048576))limit();
        int v=e.to();
        total.add(fixed(v,idperm),plus);
        int rest=(keep^both)&~((1<<e.a)-1);
        if(rest&(rest-1))idmark(v,transport(e,rest),!plus,total);
    }
}
const Arc* findpair(int u,int x,int y){
    if(x>y)swap(x,y);
    for(unsigned h=from[u];h<from[u+1];h++)if(E[h].a==x&&E[h].b==y)return &E[h];
    return nullptr;
}
struct Step{int v,remaining,len;Perm next;};
// The orbit touching the least marked coordinate must be taken first.
// Later anchors need not be in the original coordinate system.
bool orbit(int u,const Arc& first,const Perm& s,int keep,Step& out){
    int a=first.a,b=first.b,used=0,len=0;
    int x=a,y=b;
    Perm pos=idperm;
    int minus[6],plus[6];
    do{
        int mask=(1<<x)|(1<<y);
        if((mask&keep)!=mask||(mask&used)||x<a||y<a)return false;
        used|=mask;
        auto gate=len?findpair(u,pos[x],pos[y]):&first;
        if(!gate)return false;
        bool normal=pos[x]==gate->a;
        minus[len]=normal?x:y;plus[len]=normal?y:x;len++;
        for(int i=0;i<n;i++)pos[i]=gate->at(pos[i]);
        u=gate->to();
        x=s[x];y=s[y];
    }while(!(x==a&&y==b)&&!(x==b&&y==a));
    Perm act=s;
    for(int i=0;i<len;i++){
        act[minus[i]]=minus[(i+1)%len];act[plus[i]]=plus[(i+1)%len];
    }
    out.v=u;out.len=len;out.remaining=0;out.next=idperm;
    for(int i=0;i<n;i++){
        if(i>a&&((keep^used)&(1<<i)))out.remaining|=1<<pos[i];
        if(active[u]&(1<<pos[i]))out.next[pos[i]]=pos[act[i]];
    }
    int seen=0;
    for(int i=0;i<n;i++)seen|=1<<out.next[i];
    need(seen==(1<<n)-1,"port action");
    return true;
}
void symmark(int u,const Perm& s,int keep,bool plus,Sum& total){
    if(s==idperm){idmark(u,keep,plus,total);return;}
    keep&=active[u];
    if(!(keep&(keep-1)))return;
    for(unsigned h=from[u];h<from[u+1];h++){
        Step p;if(!orbit(u,E[h],s,keep,p))continue;
        if(!(++marks%1048576))limit();
        total.add(fixed(p.v,p.next),plus);
        symmark(p.v,p.next,p.remaining,!plus,total);
    }
}
U fixed(int u,const Perm& s){
    if(!u)return 1;
    if(s==idperm){
        if(trivial[u]!=~U(0))return trivial[u];
        Sum t;idmark(u,active[u],true,t);return trivial[u]=t.narrow();
    }
    U key=code(u,s);
    Cell& c=table[((key^(key>>28))*0xd6e8feb86659fd93ULL)>>(64-20)];
    if(c.code==key){hits++;return c.count;}
    miss++;Sum t;symmark(u,s,active[u],true,t);
    c={key,t.narrow()};return c.count;
}

using Poly=array<int,5>;
Sum hist[5];
void markfree(int u,const Perm& s,int keep,Poly prod){
    if(!(keep&(keep-1)))return;
    for(unsigned h=from[u];h<from[u+1];h++){
        Step p;if(!orbit(u,E[h],s,keep,p))continue;
        Poly other={};
        for(int j=0;j<=4;j++)if(prod[j]){
            need(j+p.len<=4,"free layer width");
            other[j+p.len]+=prod[j];other[j]-=prod[j];
        }
        U value=fixed(p.v,p.next);
        for(int i=0;i<=4;i++)for(int j=0;j<abs(other[i]);j++)hist[i].add(value,other[i]>0);
        markfree(p.v,p.next,p.remaining,other);
    }
}

int follow(const Net& net,Perm& ix){
    int u=root;ix=idperm;
    for(auto edge:net){
        int a=edge.first,b=edge.second;
        auto p=findpair(u,ix[a],ix[b]);
        if(!p)return -1;
        if(p->a!=ix[a])swap(ix[a],ix[b]);
        for(int i=0;i<n;i++)ix[i]=p->at(ix[i]);
        u=p->v;
    }
    return u;
}

// Low trace: a nonzero label means 1 plus the greatest number of low
// steps already taken by an input reaching this position on a pure low path.
#include <string>
unordered_map<U,int> filtered;
int restrictLow(int u,Perm c){
    U key=u;bool live=false;
    for(int i=0;i<n;i++){
        if(c[i]>=5)return u;
        if(c[i] && (span[u][0][i]>>(5-c[i]))==0)c[i]=0;
        live|=bool(c[i]);key=(key<<3)|c[i];
    }
    if(!live)return -1;
    auto q=filtered.find(key);if(q!=filtered.end())return q->second;
    need(filtered.size()<700000,"product cap");
    vector<Arc> row;
    for(unsigned h=from[u];h<from[u+1];h++){
        Arc e=E[h];Perm t={};
        for(int i=0;i<n;i++)t[e.p[i]]=c[i];
        int x=max(c[e.a],c[e.b]);
        t[e.p[e.a]]=x?x+1:0;t[e.p[e.b]]=0;
        e.v=restrictLow(e.v,t);
        if(e.v>=0)row.push_back(e);
    }
    int id=-1;
    if(!row.empty()){
        id=active.size();need(id<(1<<19)&&E.size()<1800000,"product graph size");
        unsigned bits=active[u];active.push_back(bits);trivial.push_back(~U(0));
        E.insert(E.end(),row.begin(),row.end());from.push_back(E.size());
    }
    filtered[key]=id;return id;
}
int fixedLow(int u,Perm ix,const Net& prefix){
    Perm c,t;c.fill(1);
    for(auto g:prefix){
        int a=g.first,b=g.second,h=max(c[a],c[b]);c[a]=h?h+1:0;c[b]=0;
    }
    for(int j=0;j<n;j++)t[ix[j]]=c[j];
    return restrictLow(u,t);
}
using Free=vector<int>;
string tag;
void query(int u,int mode,Perm ix,const Free& free,Perm s,int i,int lower,U type,int aut){
    if(u<0)return;
    if(i==int(free.size())){
        int mask=0;for(int j:free)mask|=1<<ix[j];
        need((mask&active[u])==unsigned(mask),"frozen free port");
        U all=fixed(u,s);
        printf("F %s %d %d %llx %llu",tag.c_str(),mode,aut,type,all);
        if(!mode){
            for(auto& x:hist)x=Sum{};
            hist[0].add(all,true);markfree(u,s,mask,Poly{{1,0,0,0,0}});
            Sum t;for(auto x:hist){printf(" %llu",x.narrow());t.add(x.narrow(),true);}
            need(t.narrow()==all,"distribution");
        }
        puts("");return;
    }
    for(int j=lower;i+j<=int(free.size());j++){
        Perm r=s;for(int z=0;z<j;z++)r[ix[free[i+z]]]=ix[free[i+(z+1)%j]];
        query(u,mode,ix,free,r,i+j,j,16*type+j,aut);
    }
}
Net readNet(){
    int m;need(scanf("%d",&m)==1&&m>=0&&m<=20,"length");Net v;
    while(m--){int a,b;need(scanf("%d%d",&a,&b)==2&&0<=a&&a<n&&0<=b&&b<n&&a!=b,"gate");v.emplace_back(a,b);}
    return v;
}
void checkCut(int u,Perm ix,const Net& actual){
    Image x=image(actual),y;int w[1716],size=x.list(w);
    for(int i=0;i<size;i++)y.mark(renameBits(w[i],ix));
    need(y==X[u],"cut image and coordinates");
}
void report(int u,Perm ix,const Net& actual){
    int roots=0;
    for(int i=0;i<n;i++){
        int v=i,h=0;
        for(auto p:actual)if(p.first==v||p.second==v){v=p.second;h++;}
        auto lengths=span[u][1][ix[v]]<<h;
        need(lengths>0&&lengths<=16,"variable H4 support");
        if(lengths==16){need(h==3,"extraneous H4");roots++;}
    }
    need(roots>0,"no H4");printf(" H=%d\n",roots);
}
void test(const Net& tree){
    char s[128];need(scanf("%120s",s)==1,"tag");tag=s;
    Net pre=readNet(),post=readNet(),bare=tree;bare.insert(bare.end(),post.begin(),post.end());
    need(image(bare)==image(pre)&&pre.size()==bare.size(),"transformation");
    int f,na,close;need(scanf("%d%d%d",&f,&na,&close)==3&&f>=3&&f<=9&&na>=1&&na<=16,"family");
    Free free(f);for(auto& i:free)need(scanf("%d",&i)==1&&0<=i&&i<n,"free port");
    vector<Perm> perms(na);
    for(auto& p:perms){
        int seen=0;for(auto& x:p){int i;need(scanf("%d",&i)==1&&0<=i&&i<n,"action");x=i;seen|=1<<i;}
        need(seen==8191,"action permutation");
    }
    Perm ix;int u=follow(post,ix);
    if(u<0){printf("EMPTY %s\n",s);return;}
    checkCut(u,ix,pre);
    printf("CASE %s f=%d K=%d",s,f,na);report(u,ix,pre);
    int a=free[0],b=free[1],c=free[2];Perm ignored;
    for(Net sort3:{Net{{a,b},{a,c},{b,c}},Net{{a,b},{b,c},{a,b}}}){
        Net ext=post;ext.insert(ext.end(),sort3.begin(),sort3.end());
        need(follow(ext,ignored)<0,"independent sorter");
    }
    for(int t=0;t<=close;t++){
        if(t){pre.emplace_back(0,1);post.emplace_back(0,1);u=follow(post,ix);if(u<0)break;checkCut(u,ix,pre);}
        int low=fixedLow(u,ix,pre);
        for(int j=0;j<na;j++){
            Perm sig;for(int i=0;i<n;i++)sig[ix[i]]=ix[perms[j][i]];
            query(u,2*t,ix,free,sig,0,1,0,j);
            query(low,2*t+1,ix,free,sig,0,1,0,j);
        }
    }
}
int main(int argc,char** argv){
    need(argc==2,"usage: count input.graph < cases");
    for(int i=0;i<n;i++)idperm[i]=i;
    auto tree=readNet();graph(argv[1],tree);
    trivial.assign(root+1,~U(0));table.resize(slots);
    int z;need(scanf("%d",&z)==1&&z>0&&z<=50,"cases");
    while(z--)test(tree);
    printf("END product=%u kept=%u marks=%llu sec=%.2f\n",unsigned(filtered.size()),unsigned(active.size()-root-1),marks,double(clock())/CLOCKS_PER_SEC);
}
