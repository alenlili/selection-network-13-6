// Direct inclusion-exclusion on all nonempty invariant matchings.
// Input coordinates are local to each node, including within a matching.
#define COUNT
#include "edges.cpp"
using Perm=array<B,11>;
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
    // 21 + 4*(n-1) bits. Last position follows from bijectivity.
    for(int i=0;i<n-1;i++)val=(val<<4)|s[i];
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
using Poly=array<int,6>;
Sum hist[6];
void enumerate(int u,const Perm& s,int keep,Poly prod){
    if(!(keep&(keep-1)))return;
    for(unsigned h=from[u];h<from[u+1];h++){
        Step p;if(!orbit(u,E[h],s,keep,p))continue;
        Poly other={};
        for(int j=0;j<=5;j++)if(prod[j]){
            need(j+p.len<=5,"layer width");
            other[j+p.len]+=prod[j];other[j]-=prod[j];
        }
        U value=fixed(p.v,p.next);
        for(int i=1;i<=5;i++)for(int j=0;j<abs(other[i]);j++)hist[i].add(value,other[i]>0);
        enumerate(p.v,p.next,p.remaining,other);
    }
}
void cycle(int left,int previous,Perm s,U type){
    if(left==0){
        for(auto& t:hist)t=Sum{};
        enumerate(root,s,active[root],Poly{{1,0,0,0,0,0}});
        printf("TYPE %llu",type);
        for(int j=1;j<=5;j++){need(hist[j].hi>=0,"negative count");printf(" %lld %llu",static_cast<long long>(hist[j].hi),hist[j].lo);}
        printf("\n");fflush(stdout);return;
    }
    for(int t=previous;t<=left;t++){
        Perm q=s;
        for(int i=0;i<t;i++)q[n-left+i]=n-left+(i+1)%t;
        cycle(left-t,t,q,type*16+t);
    }
}
int main(int argc,char** argv){
    need(argc==2,"argument");
    load(argv[1]);semantics();
    for(int i=0;i<n;i++)idperm[i]=i;
    trivial.assign(root+1,~U(0));table.resize(slots);
    cycle(n,1,idperm,0);
    printf("END marks=%llu misses=%llu hits=%llu time=%.3f\n",marks,miss,hits,double(clock())/CLOCKS_PER_SEC);
}
