// Exact bounded search for a selector avoiding certain short contraction patterns.
// C++14, one worker. First/minimum port is the smaller index in a DFS witness.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <cassert>
using namespace std;

using U=uint32_t;
constexpr int N=13, M=1716;
struct State {
    uint16_t x[M], c[N];
    // Each of the two bytes is p + 4*q. p = primary depth + 1, q = secondary depth.
    // p = 0 means no primary path. q = 0 means no secondary constraint.
    uint16_t tag[N]; // bits 4,5 trace opposite paths, bit 6 distinguished min
    uint16_t dis[N+1]; // row n/bit n for completed 3-paths
    int m;
} st[31];
int n,k,bound,mode,cap[2],sec;
long long tries,expanded,hist[31],cuts[8],limit;
int A[31], B[31];
clock_t start;
void finish(const char* name,int d,int ret) {
    printf("%s n=%d k=%d m=%d mode=%d cap=%d,%d d=%d states=%lld gates=%lld seconds=%.3f\n",
           name,n,k,bound,mode,cap[0],cap[1],d,expanded,tries,double(clock()-start)/CLOCKS_PER_SEC);
    printf("hist");for(int i=0;i<=bound;i++)printf(" %lld",hist[i]);
    printf("\ncuts");for(auto x:cuts)printf(" %lld",x);
    printf("\n");for(int i=0;i<d;i++)printf("%d:%d ",A[i],B[i]);
    puts("");fflush(stdout);exit(ret);
}
bool move_tag(const State &s, State &t, int a,int b, int flags) {
    int tag[2]={};
    for(int e=0;e<2;e++) {
        const int u=s.tag[a]>>(8*e),v=s.tag[b]>>(8*e);
        const int p=max(u&3,v&3),r=min(u&3,v&3),q=max((u>>2)&3,(v>>2)&3);
        const bool mixed=(flags&(e?1:8));
        if(mixed) {
            if(p==cap[e] || q==2) return false;
            tag[e]|=((p?p+1:0) + 4*(q?q+1:0)) << (8*e);
        }
        if((mode>>e&1) && r>=2 && (p==3 || (p==2 && mixed))) {
            tag[1-e]|=4*(r-1) << (8*e);
        }
    }
    if(mode&4) {
        bool marker=(s.tag[a]|s.tag[b])&64;
        if(!marker) {
            int active=max((s.tag[a]>>4)&3,(s.tag[b]>>4)&3);
            if((flags&1)&&active) {
                if(active==3)return false;
                tag[1]|=(active+1)<<4;
            }
            if(!(flags&1)&&active==3)return false;
        }
    }
    memcpy(t.tag,s.tag,n*sizeof(uint16_t));
    t.tag[a]=(flags&8)?tag[0]:0;
    t.tag[b]=(flags&1)?tag[1]:0;
    return true;
}
int taken[1<<N];
bool paired(const State &s,State &t,int a,int b,int flags){
    const int x=1<<a,y=1<<b,mask=x|y;
    int u=max(s.tag[a]&3,s.tag[b]&3),v=max((s.tag[a]>>8)&3,(s.tag[b]>>8)&3);
    int row=(flags&8)?a:(u==3?n:-1);
    int col=(flags&1)?b:(v==3?n:-1);
    int from=((s.tag[a]>>8&3)==v?x:0)|((s.tag[b]>>8&3)==v?y:0);
    for(int i=0;i<=n;i++){
        int r=s.dis[i]&~mask;
        if(i!=a&&i!=b){
            if(col>=0 && (s.dis[i]&from))r|=1<<col;
            t.dis[i]=r;
        }else t.dis[i]=0;
    }
    if(row>=0){
        if((s.tag[a]&3)==u)t.dis[row]|=s.dis[a]&~mask;
        if((s.tag[b]&3)==u)t.dis[row]|=s.dis[b]&~mask;
    }
    int highs=1<<n;
    for(int i=0;i<n;++i)if((t.tag[i]>>8&3)==3)highs|=1<<i;
    if(t.dis[n]&highs)return false;
    int seen=0;
    for(int i=0;i<n;i++)if((t.tag[i]&3)==3) {
        int conflict=t.dis[i]&highs;
        if(!conflict)continue;
        if((conflict&(1<<n))||(conflict&(conflict-1))||(conflict&seen))return false;
        seen|=conflict;
        int p=conflict|(1<<i);
        for(int q=0;q<t.m;q++)if((t.x[q]&p)==0||(t.x[q]&p)==p)return false;
    }
    return true;
}
bool step(const State& s,State& t,int a,int b,int left) {
    const int x=1<<a,y=1<<b,m=x|y;
    int force=0;
    for(int e=0;e<2;e++) {
        int u=s.tag[a]>>(8*e),v=s.tag[b]>>(8*e);
        if(max(u&3,v&3)==cap[e]||max((u>>2)&3,(v>>2)&3)==2)force|=1<<(3-3*e);
    }
    int flags=0;
    if(force)for(int i=0;i<s.m;i++){
        int w=s.x[i]&m;
        if((force&8 && w==m)||(force&1 && w==0)){++cuts[0];return false;}
    }
    t.m=0;
    for(int i=0;i<s.m;i++) {
        int v=s.x[i];
        flags|=1<<(((v&x)!=0)+2*((v&y)!=0));
        if((v&m)==x)v^=m;
        if(!taken[v]){taken[v]=1; t.x[t.m++]=v;}
    }
    for(int i=0;i<t.m;i++)taken[t.x[i]]=0;
    if((flags&6)!=6 || t.m>(1<<left)){++cuts[1];return false;}
    if(!move_tag(s,t,a,b,flags)){++cuts[2];return false;}
    if((mode&8)&&!paired(s,t,a,b,flags)){++cuts[6];return false;}
    if(mode&4) {
        int must=-1,mark=-1;
        for(int i=0;i<n;i++){
            if(t.tag[i]&64) mark=i;
            if((t.tag[i]&48)==48) {
                if(must>=0){++cuts[5];return false;}
                must=i;
            }
        }
        if(must>=0){
            if(mark<0){++cuts[5];return false;}
            int pair=(1<<mark)|(1<<must);
            for(int i=0;i<t.m;i++)if((t.x[i]&pair)==0||(t.x[i]&pair)==pair){++cuts[5];return false;}
        }
    }
    if(left<n-1 && t.m>left+1) {
        int piv[N]={},r=0;
        for(int i=1;i<t.m;i++) {
            int v=t.x[i]^t.x[0];
            while(v){
                int j=__builtin_ctz(v);
                if(!piv[j]){if(++r>left){++cuts[3];return false;}piv[j]=v;break;}
                v^=piv[j];
            }
        }
    }
    memset(t.c,0,n*sizeof(uint16_t));
    for(int i=0;i<t.m;i++)for(int v=t.x[i];v;v&=v-1)++t.c[__builtin_ctz(v)];
    return true;
}
U mix(U x){x^=x>>16;x*=0x7feb352dU;x^=x>>15;x*=0x846ca68bU;x^=x>>16;return x;}
int indexof[1<<N],wc;
vector<U> arena,head;
U pos=1;
bool known(const State& s,int d) {
    int ord[N],tr[N];
    U color[N], refine[N]={};
    bool ties=false;
    for(int i=0;i<n;i++) {
        ord[i]=i;
        color[i]=mix(s.c[i]+(U(s.tag[i])<<16));
        for(int j=0;j<i;j++) if(color[i]==color[j] && s.tag[i]!=257 && s.c[i] && s.c[i]<s.m) ties=true;
    }
    if(ties)for(int i=0;i<s.m;i++){
        U h=0;
        for(int v=s.x[i];v;v&=v-1)h+=color[__builtin_ctz(v)];
        h=mix(h);
        for(int v=s.x[i];v;v&=v-1)refine[__builtin_ctz(v)]+=h;
    }
    sort(ord,ord+n,[&](int a,int b){
        if(color[a]!=color[b])return color[a]<color[b];
        if(refine[a]!=refine[b]) return refine[a]<refine[b];
        return a<b;
    });
    U buf[72]={}; int h=(n+1)/2;
    for(int i=0;i<n;i++){
        tr[ord[i]]=1<<i;
        U t=s.tag[ord[i]];
        buf[i/2]|=t<<(16*(i%2));
    }
    if(mode&8){
        for(int i=0;i<=n;i++){
            int row=s.dis[i==n?n:ord[i]], bits=row&(1<<n);
            for(int v=row&((1<<n)-1);v;v&=v-1)bits|=tr[__builtin_ctz(v)];
            buf[h+i/2]|=U(bits)<<(16*(i%2));
        }
        h+=(n+2)/2;
    }
    int size=h+min(wc,(s.m+1)/2);
    if((s.m+1)/2 < wc){
        uint16_t sorted[M];
        for(int i=0;i<s.m;i++) {
            int a=0;
            for(int v=s.x[i];v;v&=v-1)a|=tr[__builtin_ctz(v)];
            sorted[i]=a;
        }
        sort(sorted,sorted+s.m);
        memcpy(buf+h,sorted,2*s.m);
    } else for(int i=0;i<s.m;i++) {
        int a=0;
        for(int v=s.x[i];v;v&=v-1)a|=tr[__builtin_ctz(v)];
        int q=indexof[a];
        buf[h+q/32]|=1u<<(q%32);
    }
    U fp=s.m;
    for(int i=0;i<size;i++)fp=(fp^buf[i])*0x9e3779b9U;
    U idx=mix(fp)&(head.size()-1);
    for(U p=head[idx];p;p=arena[p]){
        if(int(arena[p+1]>>8)==s.m&&!memcmp(buf,&arena[p+2],4*size)){
            if((arena[p+1]&255)<=unsigned(d))return true;
            arena[p+1]=d+(s.m<<8);
            return false;
        }
    }
    if(pos+2+size>arena.size())finish("MEMORY",d,3);
    arena[pos]=head[idx];head[idx]=pos;arena[pos+1]=d+(s.m<<8);
    memcpy(&arena[pos+2],buf,4*size);pos+=2+size;
    return false;
}
void dfs(int d) {
    const State &s=st[d];
    if(s.m==1)finish("FOUND",d,1);
    if(known(s,d)){++cuts[4];return;}
    ++expanded;++hist[d];
    if(expanded>limit||(!(expanded%512)&&clock()-start>sec*CLOCKS_PER_SEC))finish("CUTOFF",d,3);
    bool fresh=false;
    for(int a=0;a<n;a++) if(s.c[a] && s.c[a]<s.m){
        if((s.tag[a]&0xf0f)==257){if(fresh)continue;fresh=true;}
        bool fresh2=false;
        for(int b=a+1;b<n;b++)if(s.c[b]&&s.c[b]<s.m){
            if((s.tag[b]&0xf0f)==257){if(fresh2)continue;fresh2=true;}
            ++tries;
            if(step(s,st[d+1],a,b,bound-d-1)){
                A[d]=a;B[d]=b;dfs(d+1);
            }
        }
    }
}
void fork_prefix(int shape){
    int d=0; int mask=mode;mode&=3;
    auto touch=[&](int a,int b){
        bool ok=step(st[d],st[d+1],a,b,bound-d-1);assert(ok);
        A[d]=a;B[d]=b;++d;
    };
    touch(0,1);
    if(shape==0)touch(0,2);
    else{touch(2,3);touch(0,shape==1?2:3);}
    State& s=st[d];mode=mask;s.tag[0]|=64;
    // Shape 1: both first gates feed the min merge. Intersection with
    // both min paths needs the shared second or third gate.
    for(int i=0;i<n;i++) {
        if(i==1&&shape!=1)continue;
        if(i==2&&shape==0)continue;
        if(i==3&&shape==2)continue;
        s.tag[i]|=((s.tag[i]>>8)&3)<<4;
    }
    dfs(d);
}
int main(int argc,char**argv){
    if(argc!=10){fprintf(stderr,"n k m mode cap0 cap1 states seconds MB\n");return 2;}
    n=atoi(argv[1]);k=atoi(argv[2]);bound=atoi(argv[3]);mode=atoi(argv[4]);
    cap[0]=atoi(argv[5]);cap[1]=atoi(argv[6]);limit=atoll(argv[7]);sec=atoi(argv[8]);int mb=atoi(argv[9]);
    if(n>N||n<2||k<=0||k>=n||bound<1||bound>30||mode<0||mode>11||
       min(cap[0],cap[1])<1||max(cap[0],cap[1])>3||limit<=0||sec<1||mb<1||mb>228)return 2;
    start=clock();arena.resize(mb<<18);head.resize(1<<21);
    State&s=st[0];
    for(int v=0;v<1<<n;v++)if(__builtin_popcount(v)==k) {
        indexof[v]=s.m;s.x[s.m++]=v;
    }
    wc=(s.m+31)/32;
    for(int i=0;i<n;i++){s.tag[i]=257;s.c[i]=s.m*k/n;s.dis[i]=((1<<n)-1)^(1<<i);}
    if(mode&8)assert(cap[0]==3&&cap[1]==3);
    if(mode&4) {
        assert(n==2*k&&k>=4&&cap[0]==3&&cap[1]==3);
        for(int i=0;i<3;i++)fork_prefix(i);
    } else dfs(0);
    finish("EXHAUSTED",0,0);
}
