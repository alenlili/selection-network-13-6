/* Independent exclusion for the 14-wire 33-comparator problem.
   Compile as C++14. L1 profiles from two trees. Bounded, evictable cache. */
#include <array>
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
constexpr int N=14,M=3003,R=33,L=3;
struct Bits {
    W w[L];
    void add(const Bits &other){for(int i=0;i<L;++i)w[i]|=other.w[i];}
};
struct Frame {
    int m,used;
    int t[N]; // heap node in 2..31, or 0 if no path
    int row[M];
    Bits label[M];
    Bits eligible, left[3]; // binary, parallel subtraction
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
int kind[392];
Bits pinned;
U leaves,holes; Bits active;
using Profile=array<H,13>;
vector<Profile> available[2][27];
void tree(FILE *in,int k,int d,const vector<int> &rows,int &nodes) {
    assert(d<26);
    ++nodes;
    int prev=0;
    while(true){
        int op=fgetc(in);
        if(op==0)return;
        if(op==255){
            Profile P={}; P[0]=rows.size();
            for(int x:rows)for(;x;x&=x-1)++P[1+__builtin_ctz(x)];
            sort(P.begin()+1,P.end());
            available[k-5][d].push_back(P);
            return;
        }
        int a=op/16,b=op%16;
        assert(op>prev && a<b && b<12);
        prev=op;
        vector<int> q;
        for(int x:rows)q.push_back(((x>>a)&1)&&!((x>>b)&1)?x+(1<<b)-(1<<a):x);
        sort(q.begin(),q.end());
        q.erase(unique(q.begin(),q.end()),q.end());
        tree(in,k,d+1,q,nodes);
    }
}
void loadProfiles(int k){
    FILE* f=fopen(k==5?"../l1/u12_5.tree":
                       "../l1/u12_6.tree","rb");
    assert(f);
    for(int h:{84,49,52,1,12,k,26}){int x=fgetc(f);assert(x==h);}
    vector<int> layer;
    for(int x=0;x<4096;++x)if(__builtin_popcount(x)==k)layer.push_back(x);
    int n=0;
    tree(f,k,0,layer,n);
    assert(fgetc(f)==EOF && n==(k==5?286748:10280));fclose(f);
    Profile end={};end[0]=1;
    fill(end.end()-k,end.end(),1);
    available[k-5][26].push_back(end);
    int count=0;
    for(auto &v:available[k-5]){
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        count+=v.size();
    }
    assert(count==(k==5?135904:2121));
    cout<<"from tree k="<<k<<" nodes="<<n<<" full profiles="<<count<<endl;
}
bool project(Frame& f,int d,const Bits& tight,bool early=false){
    for(int w=0;w<L;++w)for(W q=tight.w[w];q;q&=q-1){
        int i=__builtin_ctzll(q);W b=W(1)<<i;
        int left=0;
        for(int j=2;j>=0;--j)left=left*2+bool(f.left[j].w[w]&b);
        int at=d-(7-left);
        if(at<0||at>26)return false;
        int k=kind[64*w+i];
        H c[N]={},m=0;
        for(int j=0;j<f.m;++j)if(f.label[j].w[w]&b){
            ++m;
            for(int x=f.row[j];x;x&=x-1)++c[__builtin_ctz(x)];
        }
        sort(c,c+N);
        assert(m && c[0]==0 && (k==5?c[N-1]==m:c[1]==0));
        Profile P={};P[0]=m;
        copy_n(c+k-4,12,P.begin()+1);
        const auto& list=available[k-5][at];
        if(!binary_search(list.begin(),list.end(),P)){
            if(!early)return false;
            assert(left>0);
            --left;
            for(int j=0;j<3;++j)f.left[j].w[w]=(f.left[j].w[w]&~b)|(((left>>j)&1)?b:0);
            f.eligible.w[w]&=~b;
        }
    }
    return true;
}
void init(){
    Frame &f=F[0]; f.mixed=(1<<N)-1;
    int e=0,omit=0;
    for(U z=leaves;z;z&=z-1){
        int x=__builtin_ctz(z);
        if((x&1)&&((leaves>>(x-1))&1))omit|=1<<e;
        f.t[e++]=x;
    }
    assert(e==14);
    for(int x=0;x<(1<<N);++x)if(__builtin_popcount(x)==6){
        orderOf[x]=f.m;
        f.row[f.m++]=x;
    }
    assert(f.m==M);
    int id=0;
    for(int p=1;p<(1<<N);++p){
        int len=__builtin_popcount(p);
        if(len>2 || (p&omit&~(p<<1)))continue;
        for(int v=p;;v=(v-1)&p){
            int b=id/64; W bit=W(1)<<(id%64); ++id;assert(id<=64*L);active.w[b]|=bit;
            if(len==2&&v!=p){
                pinned.w[b]|=bit;
                kind[id-1]=v?5:6;
            }
            int budget=len==2?7:(v?4:3);
            for(int j=0;j<3;++j)if((budget>>j)&1)f.left[j].w[b]|=bit;
            for(int j=0;j<N;++j)if((p>>j)&1)f.forced[j][(v>>j)&1].w[b]|=bit;
            for(int i=0;i<M;++i)if((f.row[i]&p)==v)f.label[i].w[b]|=bit;
            if(v==0)break;
        }
    }
    f.eligible=pinned; cout<<"pins="<<id<<endl;
}
double elapsed(){return chrono::duration<double>(Timer::now()-started).count();}
void report(const char *what){
    cout<<what<<" leaves="<<leaves<<" holes="<<holes<<" states="<<states<<" trials="<<pairs<<" memo="<<hits<<" seconds="<<elapsed()<<endl;
    for(auto x:depth)cout<<" "<<x;
    puts("");
    for(auto x:reject)cout<<" "<<x;
    puts("");
}
// Cache parity: for each key, compare its FULL byte string, never just the hash.
// Overwrite a collision, eviction is harmless. Direct map into a circular arena.
// A single entry holds offset, size, and wrap generation modulo 2. At wrap,
// invalidate all entries not belonging to the generation just completed.
constexpr U ARENA=84u<<20,BUCKETS=1u<<21;
unsigned char pool[ARENA];
struct Record{U start; H len; unsigned char depth,gen;};
Record table[BUCKETS];
U head; unsigned char gen=1;
bool memo(Frame &f,int d){
    int perm[N],c[N]={};
    for(int r=0;r<f.m;++r)for(int s=f.row[r];s;s&=s-1)++c[__builtin_ctz(s)];
    U h[N]={};
    for(int r=0;r<f.m;++r){
        U y=0;
        for(int s=f.row[r];s;s&=s-1){
            int j=__builtin_ctz(s);
            y+=U(c[j]+4096*f.t[j])*2654435761u;
        }
        y^=y>>15; y*=y|3;
        for(int s=f.row[r];s;s&=s-1)h[__builtin_ctz(s)]+=y;
    }
    for(int j=0;j<N;++j)perm[j]=j;
    sort(perm,perm+N,[&](int a,int b){
        if(f.t[a]!=f.t[b])return f.t[a]<f.t[b];
        if(c[a]!=c[b])return c[a]<c[b];
        if(h[a]!=h[b])return h[a]<h[b];
        return a<b;
    });
    unsigned char key[2*M+N+1]; int n=0;
    key[n++]=f.used;
    int bit[N]; H ranks[M];
    for(int i=0;i<N;++i){
        key[n++]=1+f.t[perm[i]];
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
bool budgets(const Frame &p,Frame &f,const Bits group[4],int a,int b,Bits &tight){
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
            tight.w[w]|=p.eligible.w[w]&~(u|v|t);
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
    for(int i=0;i<m;++i)for(int j=0;j<q;++j)y[i]|=((x[i]>>order[j])&1)<<j;
    return small(y,m,r);
}
// At a fork remember previously rejected next pairs as long as both
// endpoints stay unchanged. No restrictions on the orientation of a pair.
using Skip=array<H,N>;
void search(int d,Skip denied={}){
    Frame &p=F[d];
    if(p.m==1){report("SINGLETON");exit(2);}
    assert(d<R);
    int wire[32];fill(wire,wire+32,-1);
    int free=0,star=0,ready=0;
    for(int i=0;i<N;++i){
        int a=p.t[i];
        if(!a){free|=p.mixed&(1<<i);continue;}
        assert(a>=4&&a<32&&wire[a]<0);
        wire[a]=i;
        if(holes&(1u<<(a^1)))star|=1<<i;
        else if(wire[a^1]>=0)ready=a&~1;
    }
    auto attempt=[&](int i,int j){
        if(i>j)swap(i,j);
        if(denied[i]&(1<<j))return;
        Skip child=denied;
        denied[i]|=1<<j;
        ++pairs;
        Frame& f=F[d+1];
        int target=(p.t[i]?p.t[i]:p.t[j])/2;
        int a=1<<i,b=1<<j,ab=a|b;
        int seen=0;
        Bits group[4]={};
        for(int t=0;t<p.m;++t){
            int x=p.row[t],g=((x>>i)&1)+2*((x>>j)&1);
            seen|=1<<g;
            group[g].add(p.label[t]);
        }
        if((seen&6)!=6){++reject[0];return;}
        if(target&&bool(seen&8)!=(target>=4)){++reject[1];return;}
        f.mixed=p.mixed;
        if(!(seen&8))f.mixed^=a;
        if(!(seen&1))f.mixed^=b;
        Bits tight={};
        if(!budgets(p,f,group,i,j,tight)){++reject[2];return;}
        f.eligible=p.eligible;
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
        if(f.m>(1LL<<(R-d-1))){++reject[3];return;}
        if(!project(f,d+1,tight)){++reject[4];return;}
        if(d+1==12||d+1==16){
            Bits extra={};
            for(int w=0;w<L;++w)extra.w[w]=f.eligible.w[w]&~tight.w[w];
            if(!project(f,d+1,extra,true)){++reject[5];return;}
        }
        copy(p.t,p.t+N,f.t);
        f.t[i]=target>=4?target:0; f.t[j]=0;
        for(auto &x:child)x&=~ab;
        child[i]=child[j]=0;
        search(d+1,child);
    };
    if(ready){attempt(wire[ready],wire[ready+1]);return;}
    if(memo(p,d)){++hits;return;}
    if(d>=12 && R-d<=__builtin_popcount(p.mixed)+3 && !residual(p.row,p.m,R-d)){
        ++reject[6];return;
    }
    ++states;++depth[d];
    if(states%50000==0)cout<<"progress "<<states<<" "<<pairs<<" "<<elapsed()<<endl;
    if(states>=ceiling || (!(states%128) && elapsed()>seconds)){report("LIMIT");exit(3);}
    for(int a=star;a;a&=a-1)for(int b=free;b;b&=b-1)
        attempt(__builtin_ctz(a),__builtin_ctz(b));
    for(int a=free;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
        attempt(__builtin_ctz(a),__builtin_ctz(b));
}
int main(int argc,char**argv){
    if(argc!=5)return 1;
    leaves=strtoul(argv[1],nullptr,10);holes=strtoul(argv[2],nullptr,10);
    ceiling=atoi(argv[3]);seconds=atoi(argv[4]);
    assert(__builtin_popcount(leaves)==N && !(holes&leaves));
    started=Timer::now();
    init();loadProfiles(5);loadProfiles(6);
    search(0);report("EXHAUSTED");
}
