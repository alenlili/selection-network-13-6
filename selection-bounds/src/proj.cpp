#include <array>
#include <unordered_set>
#include <immintrin.h>
#include <vector>
#include <cstdio>
#include <iostream>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <cstring>
#include <chrono>
#include <cassert>
using namespace std;
using W=uint64_t;
using U=uint32_t;
using H=uint16_t;
constexpr int N=WIRES,K=5,M=N==13?1287:2002,R=3*N-10,L=(N*2+3*N*(N-1)/2+63)/64;
const int PX=1716;
W salt[4097];
using Set64=unordered_set<W>;
Set64 prior[36],live[36];
U mix(U x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;x^=x>>16;return x;}
long long livecnt[36],entries=0; int cutoff;
int restricted[512],special[512],required[512];

struct Bits {
    W w[L];
    void add(const Bits &other){for(int i=0;i<L;++i)w[i]|=other.w[i];}
};
struct Frame {
    int m,force[2];
    int c[N];
    int row[M];
    Bits label[M];
    Bits left[3]; // binary, parallel subtraction
    Bits forced[N][2]; // restrictions forcing this sign at a full-layer mixed column
    int mixed; // mask
};
Frame F[R+1];
int ceiling,seconds;
using Timer=chrono::steady_clock;
Timer::time_point started;
long long pairs,states,hits,depth[R+1],reject[10];
H orderOf[1<<N];
int pos[1<<N];

Bits active; int pass;
char path[128];
void init(){
    Frame &f=F[0]; f.mixed=(1<<N)-1;
    for(int x=0;x<(1<<N);++x)if(__builtin_popcount(x)==K){
        orderOf[x]=f.m;
        f.row[f.m++]=x;
    }
    assert(f.m==M);
    int id=0;
    for(int p=1;p<(1<<N);++p){
        int len=__builtin_popcount(p);
        if(len>2)continue;
        for(int v=p;;v=(v-1)&p){
            if(len==2 && v==p)continue;
            required[id]=len*3;
            restricted[id]=!v && (len==1||N==14);
            special[id]=len;
            int b=id/64; W bit=W(1)<<(id%64); ++id;assert(id<=64*L);active.w[b]|=bit;
            int budget=len*3;
            for(int j=0;j<3;++j)if((budget>>j)&1)f.left[j].w[b]|=bit;
            for(int j=0;j<N;++j)if((p>>j)&1)f.forced[j][(v>>j)&1].w[b]|=bit;
            for(int i=0;i<M;++i)if((f.row[i]&p)==v)f.label[i].w[b]|=bit;
            if(v==0)break;
        }
    }
    assert(id==N*2+3*N*(N-1)/2); cout<<"pins="<<id<<endl;
}
double elapsed(){return chrono::duration<double>(Timer::now()-started).count();}
void report(const char *what){
    cout<<what<<" case="<<pass<<" states="<<states<<" trials="<<pairs<<" memo="<<hits<<" seconds="<<elapsed()<<endl;
    for(auto x:depth)cout<<" "<<x;
    puts("");
    for(auto x:reject)cout<<" "<<x;
    puts("");
}
// Cache parity: for each key, compare its FULL byte string, never just the hash.
// Overwrite a collision, eviction is harmless. Direct map into a circular arena.
// A single entry holds offset, size, and wrap generation modulo 2. At wrap,
// invalidate all entries not belonging to the generation just completed.
constexpr U ARENA=120u<<20,BUCKETS=1u<<22;
unsigned char pool[ARENA];
struct Record{U start; H len; unsigned char depth,gen;};
Record table[BUCKETS];
U head; unsigned char gen=1;
bool memo(Frame &f,int d){
    int perm[N],*c=f.c;fill(c,c+N,0);
    for(int r=0;r<f.m;++r)for(int s=f.row[r];s;s&=s-1)++c[__builtin_ctz(s)];
    U h[N]={};
    for(int r=0;r<f.m;++r){
        U y=0;
        for(int s=f.row[r];s;s&=s-1){
            int j=__builtin_ctz(s);
            y+=U(c[j])*2654435761u;
        }
        y^=y>>15; y*=y|3;
        for(int s=f.row[r];s;s&=s-1)h[__builtin_ctz(s)]+=y;
    }
    for(int j=0;j<N;++j)perm[j]=j;
    sort(perm,perm+N,[&](int a,int b){

        if(c[a]!=c[b])return c[a]<c[b];
        if(h[a]!=h[b])return h[a]<h[b];
        return a<b;
    });
    unsigned char key[2*M+N+1]; int n=0;

    int bit[N]; H ranks[M];
    for(int i=0;i<N;++i){

        bit[perm[i]]=1<<i;
    }
    for(int r=0;r<f.m;++r){
        int x=0;
        for(int s=f.row[r];s;s&=s-1)x+=bit[__builtin_ctz(s)];
        ranks[r]=orderOf[x];
    }
    sort(ranks,ranks+f.m);
    int prev=0;
    for(int r=0;r<f.m;++r){
        int gap=ranks[r]-prev; prev=ranks[r];
        if(gap>=128)key[n++]=128+(gap>>7);
        key[n++]=gap&127;
    }
    U hash=5381;
    for(int i=0;i<n;++i)hash=(hash*33)^key[i];
    Record &q=table[(hash^(hash>>17))&(BUCKETS-1)];
    if(q.len==n && (q.gen==gen || q.start>=head) && !memcmp(pool+q.start,key,n)){
        if(q.depth<=d)return true;
        q.depth=d;return false;
    }
    if(head+n>ARENA){
        for(auto &x:table)if(x.gen!=gen)x.len=0;
        gen^=1; head=0;
    }
    memcpy(pool+head,key,n);
    q={head,H(n),(unsigned char)d,gen};
    head+=n;
    return false;
}
// Remaining forced constants must be consumed. Count exactly by subtracting
// one per forced wire separately in each polarity, independently per pin.
bool budgets(const Frame &p,Frame &f,const Bits group[4],int a,int b,Bits (&tight)[2]){
    memcpy(f.forced,p.forced,sizeof(f.forced));
    for(int w=0;w<L;++w){
        W all=active.w[w];
        W erased=all & ~(group[1].w[w]&group[2].w[w]);
        W x=p.left[0].w[w],y=p.left[1].w[w],z=p.left[2].w[w];
        if(erased&~(x|y|z))return false;
        f.left[0].w[w]=x^erased;
        f.left[1].w[w]=y^(erased&~x);
        f.left[2].w[w]=z^(erased&~(x|y));
        W unequal=group[1].w[w]|group[2].w[w];
        f.forced[a][0].w[w]=all^group[3].w[w];
        f.forced[a][1].w[w]=all^(group[0].w[w]|unequal);
        f.forced[b][0].w[w]=all^(group[3].w[w]|unequal);
        f.forced[b][1].w[w]=all^group[0].w[w];
        for(int sign=0;sign<2;sign++){
            W u=f.left[0].w[w],v=f.left[1].w[w],t=f.left[2].w[w];
            for(int s=f.mixed;s;s&=s-1){
                W r=f.forced[__builtin_ctz(s)][sign].w[w];
                if(r&~(u|v|t))return false;
                t^=r&~(u|v);v^=r&~u;u^=r;
            }
            tight[sign].w[w]=active.w[w]&~(u|v|t);

        }
    }
    return true;
}
// Secondary test. A subfamily on one side of a mixed column has a
// constant at the first future use of this column, saving a comparator.
// Compress a family of width at most eight into a literal 256-bit set.
using Set=array<W,4>;
struct Entry {Set all; int failed,possible;};
constexpr int SIZE=1<<19;
Entry tab[SIZE];
int highbit(int z){return 31-__builtin_clz(z);}
bool capacity(const int *x,int m,int r){
    if(r<0||m>(1LL<<r))return false;
    if(m<=r+1||r>=N-1)return true;
    int base[N]={};
    for(int i=1;i<m;i++){
        int v=x[i]^x[0];
        while(v){
            int j=highbit(v);
            if(base[j])v^=base[j];
            else{
                base[j]=v;
                if(--r<0)return false;
                break;
            }
        }
    }
    return true;
}
bool small(const int *x,int m,int r){
    if(m==1)return true;
    if(!capacity(x,m,r))return false;
    int c[8]={};
    int q=0,mask=0,choice=-1,imbalance=-1;
    for(int i=0;i<m;++i)for(int a=x[i];a;a&=a-1)++c[__builtin_ctz(a)];
    for(int j=0;j<8;++j)if(c[j]&&c[j]!=m){
        ++q;mask|=1<<j;
        if(abs(m-2*c[j])>imbalance){imbalance=abs(m-2*c[j]);choice=j;}
    }
    if(q<=3||r>=2*q-1)return true; // deliberately incomplete
    Set S={};
    for(int i=0;i<m;++i)S[x[i]>>6]|=W(1)<<(x[i]&63);
    // Reorder every subproblem by column frequency for the cache.
    // The union of set bits of all rows recovers q, since constants are gone.
    int order[8],z=0,remap[8]={};
    for(int u=mask;u;u&=u-1){
        int j=__builtin_ctz(u),v=z++;
        while(v && c[order[v-1]]>c[j]){order[v]=order[v-1];--v;}
        order[v]=j;
    }
    for(int i=0;i<q;++i)remap[order[i]]=1<<i;
    Set key={};
    for(int i=0;i<m;++i){
        int k=0;
        for(int u=x[i];u;u&=u-1)k|=remap[__builtin_ctz(u)];
        key[k>>6]|=W(1)<<(k&63);
    }
    W h=43;
    for(auto word:key){h=(h^word)*11400714819323198485ULL;h^=h>>32;}
    auto &row=tab[h&(SIZE-1)];
    if(row.all==key){
        if(row.failed>=r)return false;
        if(row.possible&&row.possible<=r)return true;
    }
    auto expand=[&](){
        int y[70]; // uniform weight on <=8 bits
        if(q>=6){
            int n=0;
            for(int i=0;i<m;++i)if(((x[i]>>choice)&1)==(2*c[choice]>=m))y[n++]=x[i];
            if(!small(y,n,r-1))return false;
        }
        pair<int,int> opt[28];int count=0;
        for(int u=mask;u;u&=u-1)for(int v=u&(u-1);v;v&=v-1){
            int a=u&-u,b=v&-v;
            int ta=0,tb=0;
            for(int i=0;i<m;++i){
                int z=x[i]&(a|b);ta+=(z==a);tb+=(z==b);
            }
            if(ta&&tb)opt[count++]={-min(ta,tb),a|b};
        }
        sort(opt,opt+count);
        for(int j=0;j<count;++j){
            int ab=opt[j].second,a=ab&-ab,n=0;
            for(int i=0;i<m;++i){
                int z=x[i];
                if((z&ab)==a){
                    z^=ab;
                    // Its switched partner, if present, is itself unchanged.
                    if((S[z>>6]>>(z&63))&1)continue;
                }
                y[n++]=z;
            }
            if(small(y,n,r-1))return true;
        }
        return false;
    };
    bool ok=expand();
    if(row.all!=key)row={key,0,0};
    if(ok)row.possible=r;else row.failed=r;
    return ok;
}
bool residual(const int *x,int m,int r){
    if(m<=1)return true;
    if(!capacity(x,m,r))return false;
    int count[N]={};
    for(int i=0;i<m;++i)for(int a=x[i];a;a&=a-1)++count[__builtin_ctz(a)];
    int order[N],q=0,which=-1,worst=-1;
    for(int j=0;j<N;++j)if(count[j]&&count[j]!=m){
        order[q++]=j;
        if(abs(2*count[j]-m)>worst){worst=abs(2*count[j]-m);which=j;}
    }
    if(r>=2*q-1 || q<4)return true;
    if(q>8){
        int y[M],n=0;
        for(int i=0;i<m;++i)if(((x[i]>>which)&1)==(2*count[which]>=m))y[n++]=x[i];
        return residual(y,n,r-1);
    }
    sort(order,order+q,[&](int a,int b){return count[a]<count[b];});
    int y[70]={};assert(m<=70);
    int mask=0;for(int j=0;j<q;++j)mask|=1<<order[j];for(int i=0;i<m;++i)y[i]=_pext_u32(x[i],mask);
    return small(y,m,r);
}
using Skip=array<H,N>;
// An optimal 14-wire half selector has neither an overlap nor a crossed pair.
// Compress all fifteen projections into 15-bit masks.

struct Lineage{
    int type[N],partner[N];
    void start(){fill(type,type+N,2);}
    bool change(int a,int b,Frame&f){
        if(type[a]==2&&type[b]==2){
            type[a]=3;type[b]=4;partner[a]=b;partner[b]=a;
        }else type[a]=type[b]=0;
        return true;
    }
    bool earlier(int i,int j)const{return false;}
};
struct Equiv{
    int twin[N],isolated[N],lows[N],count;
    void init(Frame &p,const Lineage& t){
        count=0;
        for(int i=0;i<N;++i)isolated[i]=-1;
        for(int i=0;i<N;++i)if(t.type[i]==3&&t.type[t.partner[i]]==4){
            int j=t.partner[i];
            lows[count++]=i;isolated[i]=0;isolated[j]=1;
        }
        for(int r=0;r<p.m;++r)pos[p.row[r]]=1;
        for(int i=0;i<N;++i){
            twin[i]=i;
            if(!(p.mixed&(1<<i)))continue;
            for(int j=0;j<i;++j)if(twin[j]==j&&p.c[i]==p.c[j]){
                int m=(1<<i)|(1<<j);
                int r=0;
                for(;r<p.m;++r){
                    int x=p.row[r];
                    if((x&m)==(1<<i)&&!pos[x^m])break;
                }
                if(r==p.m){twin[i]=j;break;}
            }
        }
        for(int r=0;r<p.m;++r)pos[p.row[r]]=0;
    }
    int key(int i,int j,const Lineage& t)const{
        if(count>=2){
            int x=isolated[i],y=isolated[j];
            bool same=x>=0&&t.partner[i]==j;
            if(x>=0)i=x?t.partner[lows[0]]:lows[0];
            if(y>=0){
                int a=lows[x>=0&&!same?1:0]; j=y?t.partner[a]:a;
            }
        }
        int a=twin[i],b=twin[j];
        if(a>b)swap(a,b);
        return 16*a+b;
    }
};
// A first touch must settle each column whose constant deficit is tight.


Set64 u12[27];
Bits checks;
W signature(int m,const int *c,int skip=0){
    U lo=mix(m+173)-skip*mix(173),hi=mix(PX-m+173)-skip*mix(PX+173);
    for(int i=0;i<N;i++){lo+=mix(c[i]+173);hi+=mix(PX-c[i]+173);}
    return (W(lo)<<32)|hi;
}
void load(const char *f,Set64 *out){
    FILE *s=fopen(f,"r");assert(s);
    int d,k=0;U a,b;
    while(fscanf(s,"%d%x%x",&d,&a,&b)==3){
       assert(d>=0&&d<=32);
       out[d].insert((W(a)<<32)|b);k++;
    }
    assert(feof(s));fclose(s);
    cout<<"profiles "<<f<<" "<<k<<endl;
}
bool project(Frame &f,int d,Bits (&tight)[2]){
 for(int w=0;w<L;w++)for(W z=checks.w[w]&(tight[0].w[w]|tight[1].w[w]);z;z&=z-1){
    W bit=z&-z;int id=w*64+__builtin_ctzll(bit),left=0;
    for(int h=0;h<3;h++)if(f.left[h].w[w]&bit)left+=1<<h;
    int at=d-required[id]+left;
    if(at<3)continue;
    int c[N]={},m=0;
    for(int r=0;r<f.m;r++)if(f.label[r].w[w]&bit){
      ++m;
      for(int x=f.row[r];x;x&=x-1)++c[__builtin_ctz(x)];
    }
    if(N-special[id]==12){
       if(at>26||!u12[at].count(signature(m,c,special[id])))return false;
    }else if(at>29||!prior[at].count(signature(m,c,1)))return false;
 }
 return true;
}
bool advance(int d,int i,int j){
    Frame &p=F[d-1],&f=F[d];
    int a=1<<i,b=1<<j,ab=a|b;
    bool stop0=p.force[0]&ab,stop1=p.force[1]&ab;
    if(stop0||stop1)for(int r=0;r<p.m;++r){
        int z=p.row[r]&ab;
        if((stop0&&z==ab)||(stop1&&!z)){++reject[0];return false;}
    }
    Bits group[4]={};
    int seen=0;
    for(int k=0;k<p.m;++k){
        int z=p.row[k],pattern=((z>>i)&1)+2*((z>>j)&1);
        seen|=1<<pattern;group[pattern].add(p.label[k]);
    }
    if((seen&6)!=6){++reject[1];return false;}
    f.mixed=p.mixed;
    if(!(seen&8))f.mixed^=a;
    if(!(seen&1))f.mixed^=b;
    Bits tight[2]={};
    if(!budgets(p,f,group,i,j,tight)){++reject[2];return false;}

    f.m=0;
    for(int k=0;k<p.m;++k){
        int z=p.row[k];if((z&ab)==a)z^=ab;
        if(pos[z])f.label[pos[z]-1].add(p.label[k]);
        else {
            f.label[f.m]=p.label[k];f.row[f.m++]=z;
            pos[z]=f.m;
        }
    }
    for(int t=0;t<f.m;++t)pos[f.row[t]]=0;
    if(f.m>(1LL<<(R-d))){++reject[3];return false;}
    if(!project(f,d,tight)){++reject[4];return false;}
    for(int e=0;e<2;++e){
        f.force[e]=p.force[e]&~ab;
        for(int w=0;w<L;++w){
            W flags=tight[e].w[w];
            if(!flags)continue;
            for(int s=f.mixed&~f.force[e];s;s&=s-1){
                int k=__builtin_ctz(s);
                if(f.forced[k][e].w[w]&flags)f.force[e]|=1<<k;
            }
        }
    }
    return true;
}

bool search(int d,Lineage t){
    Frame &p=F[d];
    bool isdup=memo(p,d); W code=signature(p.m,p.c);
    if(isdup){++hits;return live[d].count(code)>0;}
    if(d>=10&&R-d<=__builtin_popcount(p.mixed)+2&&!residual(p.row,p.m,R-d)){
        ++reject[6];return false;
    }
    ++states;++depth[d];
    if(states%100000==0)cout<<"progress "<<states<<" "<<pairs<<" kept "<<entries<<" "<<elapsed()<<endl;
    if(states>=ceiling || (!(states%128)&&elapsed()>seconds)){report("LIMIT");exit(3);}
    bool ok=(p.m==1||d==cutoff);
    if(!ok){
      Equiv eq;eq.init(p,t);
      bool taken[256]={};
      for(int x=p.mixed;x;x&=x-1)for(int y=x&(x-1);y;y&=y-1){
        int i=__builtin_ctz(x),j=__builtin_ctz(y),k=eq.key(i,j,t);
        if(taken[k])continue;
        taken[k]=true;
        ++pairs;
        if(advance(d+1,i,j)){
          Lineage b=t;b.change(i,j,F[d+1]);
          if(search(d+1,b))ok=true;
        }
      }
    }
    if(ok){entries+=live[d].insert(code).second;livecnt[d]++;}
    return ok;
}
int main(int argc,char**argv){
    if(argc!=5)return 1;
    ceiling=atoi(argv[1]);seconds=atoi(argv[2]);cutoff=atoi(argv[3]);
    assert(cutoff<=R&&cutoff>0);
    started=Timer::now();init();
    for(int i=0;i<512;i++)if(restricted[i])checks.w[i/64]|=W(1)<<(i%64);
    load("u12_5.txt",u12);
    if(N==14)load("u13_5.txt",prior);
    Lineage t={};t.start();
    bool ok=search(0,t);assert(ok);
    report("DONE");
    FILE*out=fopen(argv[4],"wb");assert(out);
    for(int d=0;d<=cutoff;d++){
      cout<<"level "<<d<<" "<<depth[d]<<" "<<livecnt[d]<<" "<<live[d].size()<<endl;
      vector<W> sorted(live[d].begin(),live[d].end());sort(sorted.begin(),sorted.end());
      for(auto q:sorted)fprintf(out,"%d %08x %08x\n",d,U(q>>32),U(q));
    }
    assert(!ferror(out));fclose(out);
}
