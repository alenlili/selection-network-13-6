// Exhaustive insertion of a marked four-comparator descending path into U6(12).
// Input 26 bytes per base, one nibble per operand, min first (classes catalogue).
#ifdef LEAN_CLANG
using uint64_t=unsigned long long;
using clock_t=long;
struct FILE;
extern "C" {
    int printf(const char *,...);
    void* memset(void*,int,unsigned long long);
    void abort();
    long clock();
    FILE *fopen(const char*,const char*);
    int fclose(FILE*);
    int fflush(FILE*);
    int ferror(FILE*);
    int fseek(FILE*,long,int);
    unsigned long long fread(void*,unsigned long long,unsigned long long,FILE*);
    unsigned long long fwrite(const void*,unsigned long long,unsigned long long,FILE*);
    int atoi(const char*);
}
int min(int a,int b){return a<b?a:b;}
int max(int a,int b){return a>b?a:b;}
void swap(int&a,int&b){int t=a;a=b;b=t;}
#define assert(cond) ((cond)?void(0):abort())
#define CLOCKS_PER_SEC 1000
#define SEEK_SET 0
#else
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <cassert>
using namespace std;
#endif

using U=uint64_t;
using B=unsigned char;
constexpr int N=12,M=26,S=64,T=13,R=792;
struct Bits {
    U w[T];
    bool any()const{U a=0;for(auto v:w)a|=v;return a;}
    Bits operator&(const Bits& y)const{Bits a;for(int k=0;k<T;k++)a.w[k]=w[k]&y.w[k];return a;}
    bool hits(const Bits&y)const{for(int k=0;k<T;k++)if(w[k]&y.w[k])return true;return false;}
};
inline U bit(int j){return U(1)<<j;}
Bits input[N],mask;
void setup(){
    int t=0;
    for(int x=0;x<4096;x++)if(__builtin_popcount(x)==5){
        int row=(t*383)%R;
        for(int i=0;i<N;i++)if(x>>i&1)input[i].w[row/64]|=bit(row%64);
        mask.w[t/64]|=bit(t%64);++t;
    }
    assert(t==R);
}
// Transpose bits. In row x, bit y becomes row y, bit x.
void transpose(U* a){
    for(int step=32;step;step>>=1){
        U left=~U(0)/((U(1)<<step)+1);
        for(int b=0;b<64;b+=step*2)for(int i=b;i<b+step;i++){
            U t=((a[i]>>step)^a[i+step])&left;
            a[i]^=t<<step;a[i+step]^=t;
        }
    }
}
struct Gate {int p,q;};
struct Base {
    U ban[S],good[T*64];
    Bits value[S],fail[S];
    Gate pred[M]; int end[N],next[S];
    void init(B*g){
        for(int i=0;i<N;i++){
            value[i]=input[i];ban[i]=bit(i);end[i]=i;
        }
        for(int i=0;i<M;i++){
            int a=g[i]>>4,b=g[i]&15;
            assert(a<N && b<N && a!=b);
            int p=end[a],q=end[b],l=N+2*i;
            pred[i]={p,q};next[p]=next[q]=i;
            end[a]=l;end[b]=l+1;
            ban[l]=ban[p]|ban[q]|bit(l);
            ban[l+1]=ban[p]|ban[q]|bit(l+1);
            for(int j=0;j<T;j++){
                U x=value[p].w[j],y=value[q].w[j];
                value[l].w[j]=x&y;value[l+1].w[j]=x|y;
            }
        }
        for(int i=0;i<N;i++){
            int x=end[i];next[x]=-1;fail[x]=(i<6)?mask:Bits{};
        }
        for(int i=M-1;i>=0;i--){
            int p=pred[i].p,q=pred[i].q,l=N+2*i;
            for(int j=0;j<T;j++){
                U x=value[p].w[j],y=value[q].w[j];
                U a=fail[l].w[j],b=fail[l+1].w[j];
                fail[p].w[j]=~x&((y&a)|(~y&b));
                fail[q].w[j]=~y&((x&a)|(~x&b));
            }
        }
        for(int j=0;j<T;j++){
            for(int i=0;i<S;i++)good[64*j+i]=~(value[i].w[j]|fail[i].w[j]);
            transpose(good+64*j);
        }
    }
};
long long rawCount=0,pairs=0,triples=0,tested=0,viable=0,contrib=0,scanned=0;
int baseID;
Base z;
FILE*output;
struct Orbit {
    B roots[6],d,mate[S]; // smaller input gives a canonical choice for each unconstrained leaf pair
    B p[720][S];int size;
    int color[M];int trail[M];
    U freeB;
    void init(){
        d=0;size=0;freeB=0;
        for(int j=0;j<S;j++)mate[j]=j;
        for(int j=M-1;j>=0;j--){
            int x=z.next[N+2*j],y=z.next[N+2*j+1];
            unsigned u=x<0?17:color[x],v=y<0?29:color[y];
            color[j]=u*0x9e3779b9U+(v^(v>>9));
            auto r=z.pred[j];
            if(r.p<N && r.q<N){
                roots[d++]=j;mate[r.p]=r.q;mate[r.q]=r.p;
                freeB|=bit(max(r.p,r.q));
            }
        }
        // Only permute sources with the same downstream signature.
        extend(0,0);
        assert(size);
    }
    void extend(int depth,int used){
        if(depth<d){
            for(int i=0;i<d;i++)if(!(used>>i&1)&&color[roots[i]]==color[roots[depth]]){
                trail[roots[depth]]=roots[i];extend(depth+1,used|1<<i);
            }
            return;
        }
        B *f=p[size];
        for(int i=0;i<M;i++){
            int a=z.pred[i].p,b=z.pred[i].q;
            if(a<N && b<N){
                Gate t=z.pred[trail[i]];
                f[min(a,b)]=min(t.p,t.q);f[max(a,b)]=max(t.p,t.q);
            }else{
                if(a<N)swap(a,b);
                int j=z.next[f[a]];if(j<0)return;
                Gate t=z.pred[j];int q=f[a]==t.p?t.q:t.p;
                if(b<N){if(q>=N)return;f[b]=q;}
                else if(f[b]!=q)return;
                trail[i]=j;
            }
            f[N+2*i]=N+2*trail[i];f[N+2*i+1]=N+2*trail[i]+1;
        }
        U union_bits=0;
        for(int j=0;j<S;j++){
            if(size==0)assert(f[j]==j);
            assert(f[j]<S);
            union_bits|=bit(f[j]);
            assert((z.next[j]<0)==(z.next[f[j]]<0));
        }
        assert(union_bits==~U(0));
        ++size;
    }
    bool pair_ok(int a,int b,bool& other){
        if((freeB&bit(a))||((freeB&bit(b))&&mate[b]!=a))return false;
        if(mate[a]==b)other=false;
        for(int j=1;j<size;j++){
            int x=p[j][a],y=p[j][b];
            if(x==b && y==a)other=false;
            if(min(x,y)<a||(min(x,y)==a&&max(x,y)<b))return false;
        }
        return true;
    }
    bool rest_ok(int a,int b,int c,int e){
        U seen=bit(a)|bit(b)|bit(c);
        if((freeB&bit(e))&&!(seen&bit(mate[e])))return false;
        for(int j=1;j<size;j++)if(p[j][a]==a&&p[j][b]==b){
            if(p[j][c]<c||(p[j][c]==c&&p[j][e]<e))return false;
        }
        return true;
    }
} orbit;
int lowhist[14][14]={}, nonunique[14][14]={};
long long restored=0;
void accept(int a,int b,int c,int d){
    int marks[]={a,b,c,d};
    int low[S]={},high[S]={};
    // Compute route lengths backwards through the bottom and inserted gates.
    // The next insertion is only met again at a later slot.
    int mark[S];memset(mark,-1,sizeof mark);
    for(int i=0;i<4;i++)mark[marks[i]]=i;
    for(int j=0;j<N;j++)if(mark[z.end[j]]>=0){
        int p=z.end[j];low[p]=4-mark[p];high[p]=1;
    }
    for(int i=M-1;i>=0;i--){
        int p=z.pred[i].p,q=z.pred[i].q,l=N+2*i;
        int both[2]={p,q};
        for(int u:both){
            low[u]=mark[u]>=0?4-mark[u]:low[l]+1;
            high[u]=high[l+1]+1+(mark[u]>=0);
        }
    }
    int nt=1,ht=0;
    for(int i=0;i<N;i++){
        assert(low[i]<=4 && high[i]<=4);
        nt+=low[i]==4;ht+=high[i]==4;
    }
    ht+=high[a]==4;
#ifdef AMBIGUOUS
    if(nt==1+(a<N))return;
#endif
    ++rawCount;
    if(nt!=1+(a<N)){++tested;++nonunique[nt][ht];}
    ++lowhist[nt][ht];
    int stab=1;
    for(int i=1;i<orbit.size;i++)
        stab+=orbit.p[i][a]==a&&orbit.p[i][b]==b&&orbit.p[i][c]==c&&orbit.p[i][d]==d;
    U choices=0;
    for(int v:marks)if(orbit.mate[v]!=v)choices|=bit(min(v,int(orbit.mate[v])));
    int multiplicity=orbit.size<<__builtin_popcountll(choices);
    assert(!(multiplicity%stab));restored+=multiplicity/stab;
    if(output){
        B record[]={B(baseID),B(baseID>>8),B(baseID>>16),B(a),B(b),B(c),B(d)};
        if(fwrite(record,1,7,output)!=7)abort();
    }
}
void process(){
    orbit.init();
#ifdef AMBIGUOUS
    U reaches[4]={bit(N)-1,0,0,0};
    for(int i=0;i<M;i++){
        U contact=bit(z.pred[i].p)|bit(z.pred[i].q);
        for(int j=0;j<3;j++)if(reaches[j]&contact)reaches[j+1]|=bit(N+2*i);
    }
#endif
    U first=0;
    for(int i=0;i<S;i++)if(!z.fail[i].any()&&z.value[i].any())first|=bit(i);
    for(int a=0;a<S;a++)for(int b=a+1;b<S;b++){
        if(!(first&(bit(a)|bit(b))))continue;
        bool other=true;
        if(!orbit.pair_ok(a,b,other))continue;
        bool ab=(first&bit(a))&&!(z.ban[a]&bit(b))&&!z.value[a].hits(z.fail[b]);
        bool ba=other&&(first&bit(b))&&!(z.ban[b]&bit(a))&&!z.value[b].hits(z.fail[a]);
        if(!(ab||ba))continue;
#ifdef AMBIGUOUS
        U from_second=((ab && (reaches[1]&bit(b))) || (ba && (reaches[1]&bit(a))))?~U(0):0;
#endif
        const Bits rem=z.value[a]&z.value[b];
        if(!rem.any())continue;
        U slots=~(z.ban[a]|z.ban[b]);
        ++pairs;
        U allowed=~orbit.freeB|bit(orbit.mate[a])|bit(orbit.mate[b]);
#ifdef AMBIGUOUS
        // A third low output on a low path must already be a rejected terminal.
        // It can never be the last successful insertion slot.
        allowed&=(from_second|reaches[2]);
#endif
        for(U cc=slots&allowed;cc;cc&=cc-1){
            int c=__builtin_ctzll(cc);
            if(rem.hits(z.fail[c]))continue;
            ++triples;
            U dd=slots&~z.ban[c];
            bool some=false;
            for(int j=0;j<T&&dd;j++){
                U w=rem.w[j]&z.value[c].w[j];
                if(w){
                    some=true;
                    do{dd&=z.good[j*64+__builtin_ctzll(w)];w&=w-1;}while(w&&dd);
                }
            }
            if(!some)continue;
            for(;dd;dd&=dd-1){
                int d=__builtin_ctzll(dd);
                if(!orbit.rest_ok(a,b,c,d))continue;
                if(ab)accept(a,b,c,d);
                if(ba)accept(b,a,c,d);
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc<5||argc>7){printf("catalogue start stop seconds [output|-] [counts]\n");return 2;}
    FILE*f=fopen(argv[1],"rb");if(!f)return 2;
    int begin=atoi(argv[2]),end=atoi(argv[3]),sec=atoi(argv[4]);
    if(begin<0||end<=begin||end>574968||sec<1||fseek(f,begin*26,SEEK_SET))return 2;
    if(argc>=6&&argv[5][0]!='-'){if(FILE*old=fopen(argv[5],"rb")){fclose(old);return 2;}output=fopen(argv[5],"wb");if(!output)return 2;}
    FILE *counts=nullptr;
    if(argc>=7){if(FILE*old=fopen(argv[6],"rb")){fclose(old);return 2;}counts=fopen(argv[6],"wb");if(!counts)return 2;}
    clock_t start=clock();setup();
    for(baseID=begin;baseID<end;baseID++){
        B g[26];if(fread(g,1,26,f)!=26)abort();z.init(g);
        long long old=rawCount;
        process();++scanned;
        viable+=rawCount>old;
        if(counts){
            unsigned now=unsigned(rawCount-old);
            B rec[]={B(now),B(now>>8),B(now>>16),B(now>>24)};
            if(fwrite(rec,1,4,counts)!=4)abort();
        }
        if(scanned%25000==0){
            printf("PROGRESS %lld %.3f marked=%lld multiple=%lld\n",scanned,double(clock()-start)/CLOCKS_PER_SEC,rawCount,tested);
            fflush(nullptr);
        }
        if((scanned%256==0)&&clock()-start>sec*CLOCKS_PER_SEC)break;
    }
    if(output&&(ferror(output)||fclose(output)!=0))abort();
    if(counts&&(ferror(counts)||fclose(counts)!=0))abort();
    fclose(f);
    printf("%s begin=%d stop=%lld scanned=%lld positive=%lld pairs=%lld triples=%lld marked=%lld seconds=%.3f\n",
           begin+scanned==end?"COMPLETE":"CUTOFF",begin,begin+scanned,scanned,viable,pairs,triples,rawCount,double(clock()-start)/CLOCKS_PER_SEC);
    for(int i=0;i<=13;i++)for(int j=0;j<=13;j++)if(lowhist[i][j])printf("marked %d %d %d\n",i,j,lowhist[i][j]);
    printf("multiple_start_gates %lld restored_raw %lld\n",tested,restored);
    for(int i=0;i<=13;i++)for(int j=0;j<=13;j++)if(nonunique[i][j])printf("ambiguous %d %d %d\n",i,j,nonunique[i][j]);
    return begin+scanned==end ? 0:3;
}
