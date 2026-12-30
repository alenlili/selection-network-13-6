/* Independent exclusion for the 14-wire 33-comparator problem.
   Compile as C++14. Optional L1 profiles from two trees. Bounded, evictable cache. */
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
constexpr int N=14,M=3003,R=33,L=7;
struct Bits {
    W w[L];
    void add(const Bits &other){for(int i=0;i<L;++i)w[i]|=other.w[i];}
};
struct Frame {
    int m,used;
    int t[N]; // -1 untouched, 0 no route, 1 or 2 after first, 3 after second (charged)
    int row[M];
    Bits label[M];
    Bits left[3]; // binary, parallel subtraction
    Bits forced[N][2]; // restrictions forcing this sign at a full-layer mixed column
    int mixed; // mask
};
Frame F[R+1];
int allowance, ceiling,seconds;
using Timer=chrono::steady_clock;
Timer::time_point started;
long long pairs,states,hits,depth[R+1],reject[10];
H orderOf[1<<N];
int pos[1<<N];
int kind[392];
Bits pinned;
bool useProfiles;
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
bool project(const Frame& f,int d,const Bits& tight){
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
        if(!binary_search(list.begin(),list.end(),P))return false;
    }
    return true;
}
void init(){
    Frame &f=F[0]; f.mixed=(1<<N)-1;
    fill(f.t,f.t+N,-1);
    for(int x=0;x<(1<<N);++x)if(__builtin_popcount(x)==6){
        orderOf[x]=f.m;
        f.row[f.m++]=x;
    }
    assert(f.m==M);
    int id=0;
    for(int p=1;p<(1<<N);++p){
        int len=__builtin_popcount(p);
        if(len>2)continue;
        for(int v=p;;v=(v-1)&p){
            int b=id/64; W bit=W(1)<<(id%64); ++id;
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
    assert(id==392);
}
double elapsed(){return chrono::duration<double>(Timer::now()-started).count();}
void report(const char *what){
    cout<<what<<" limit="<<allowance<<" states="<<states<<" trials="<<pairs<<" memo="<<hits<<" seconds="<<elapsed()<<endl;
    for(auto x:depth)cout<<" "<<x;
    puts("");
    for(auto x:reject)cout<<" "<<x;
    puts("");
}
// Cache parity: for each key, compare its FULL byte string, never just the hash.
// Overwrite a collision, eviction is harmless. Direct map into a circular arena.
// A single entry holds offset, size, and wrap generation modulo 2. At wrap,
// invalidate all entries not belonging to the generation just completed.
constexpr U ARENA=112u<<20,BUCKETS=1u<<22;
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
        W all=w==L-1?255:~W(0);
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
            tight.w[w]|=pinned.w[w]&~(u|v|t);
        }
    }
    return true;
}
void dfs(int d){
    Frame &p=F[d];
    if(p.m==1){report("FOUND");exit(2);}
    if(memo(p,d)){++hits;return;}
    ++depth[d];++states;
    if(states>=ceiling || (!(states%128) && elapsed()>seconds)){report("LIMIT");exit(3);}
    assert(d<R);
    Frame &f=F[d+1];
    // Accept at most two untouched endpoints in this ordered list of pairs.
    int raw=0;
    for(int j=0;j<N;++j)if(p.t[j]==-1)raw|=1<<j;
    int fresh=raw&-raw;
    int live=p.mixed & ~raw;
    auto next=[&](int a,int b){
        ++pairs;
        int u=1<<a,v=1<<b,mask=u|v;
        int charge=max(p.t[a],0)+max(p.t[b],0);
        bool stop=p.used+charge>allowance; // tag 3 may never continue in a mixed column
        int seen=0;
        for(int i=0;i<p.m;++i){
            int x=p.row[i]&mask;
            if(x==mask&&stop){++reject[0];return;}
            seen|=1<<((x==u)?1:(x==v)?2:x?3:0);
            if(seen==15)break;
        }
        if((seen&6)!=6){++reject[1];return;}
        Bits group[4]={};
        for(int i=0;i<p.m;++i){
            int x=p.row[i];
            group[((x>>a)&1)+2*((x>>b)&1)].add(p.label[i]);
        }
        f.mixed=p.mixed;
        if(!(seen&8))f.mixed^=u;
        if(!(seen&1))f.mixed^=v;
        Bits tight={};
        if(!budgets(p,f,group,a,b,tight)){++reject[2];return;}
        f.used=p.used+((seen&8)?charge:0);
        copy(p.t,p.t+N,f.t);
        f.t[a]=charge?3:((p.t[a]==-1)+(p.t[b]==-1));
        f.t[b]=0;
        f.m=0;
        for(int i=0;i<p.m;++i){
            int x=p.row[i];
            if((x&mask)==u)x+=v-u;
            if(pos[x])f.label[pos[x]-1].add(p.label[i]);
            else{
                f.label[f.m]=p.label[i];f.row[f.m++]=x;
                pos[x]=f.m;
            }
        }
        for(int i=0;i<f.m;++i)pos[f.row[i]]=0;
        if(f.m>(1LL<<(R-d-1))){++reject[3];return;}
        if(useProfiles&&!project(f,d+1,tight)){++reject[4];return;}
        dfs(d+1);
    };
    if(raw!=fresh)next(__builtin_ctz(raw),__builtin_ctz(raw^fresh));
    for(int s=live;s;s&=s-1){
        int a=__builtin_ctz(s);
        if(fresh)next(a,__builtin_ctz(raw));
        for(int r=s&(s-1);r;r&=r-1)next(a,__builtin_ctz(r));
    }
}
int main(int argc,char** argv){
    if(argc!=4 && !(argc==5&&!strcmp(argv[4],"trees")))return 1;
    allowance=atoi(argv[1]);ceiling=atoi(argv[2]);seconds=atoi(argv[3]);
    if(allowance<0||allowance>1||ceiling<1||seconds<1)return 1;
    started=Timer::now(); init();useProfiles=argc==5;
    if(useProfiles){loadProfiles(5);loadProfiles(6);}
    dfs(0);report("EXHAUSTED");
}


