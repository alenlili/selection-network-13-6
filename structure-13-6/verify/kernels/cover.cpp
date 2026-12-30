// Independent size-exact enumeration. No external tables, trees or input graph.
#include <algorithm>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <ctime>
using namespace std;
using U=uint64_t;
using Mask=unsigned;
void check(bool b,const char* reason){if(!b){fprintf(stderr,"STOP %s\n",reason);exit(2);}}
struct Mass{
    unsigned x[3]={};
    bool any()const{return x[0]|x[1]|x[2];}
    void add(const Mass& v){
        unsigned c=0;for(int i=0;i<3;i++){
            unsigned q=x[i]+v.x[i]+c;c=q>=1000000000;x[i]=q-c*1000000000;
        }
        check(!c,"mass overflow");
    }
    void print()const{
        int i=2;while(i&&!x[i])--i;
        printf("%u",x[i]);while(i)printf("%09u",x[--i]);
    }
};
constexpr int N=11,W=462;
struct State{
    // For each attained word, the union of single-input restrictions admitting that word.
    int z,word[W];Mask pin[W];
    Mask occ[2][N]; // restrictions where column takes value 0 or 1
    Mask paid[7];   // at least j discarded gates
};
struct Base{
    int n,k,budget;
    unordered_set<U> profile[24];
    int count()const{int t=0;for(auto& x:profile)t+=x.size();return t;}
};
int n,k,budget,idx[1<<N],pos[1<<N],cap[2],maxcap;
Mask group[2],all;
Base *dep[2],*output;
bool exact;
int maxSec,workLimit,work,alive,stage_start;
long long pairs,queries,over,profilemiss,forced;
int mixvalue[W+1];
unsigned stir(unsigned x){x^=x<<13;x^=x>>17;x^=x<<5;return x*0x8da6b343u;}
U profile(int z,const int* col,int skip,bool invert){
    // Commutative necessary filter. A collision can only keep more branches.
    U s=U(z)*0x3c79ac492ba7b653ULL;
    for(int i=0;i<n;i++)if(i!=skip){
        U a=(invert?z-col[i]:col[i])+0x12345ULL;
        a*=0x9e3779b97f4a7c15ULL;a^=a>>25;s+=a*a;
    }
    return s;
}
bool present(const State& s,int j,int d,int lost){
    int bit=j/n;
    check(dep[bit]&&d>=lost,"pin depth");
    int sum[N]={},z=0;
    for(int i=0;i<s.z;i++)if(s.pin[i]&(1u<<j)){
        z++;
        for(int f=s.word[i];f;f&=f-1)sum[__builtin_ctz(f)]++;
    }
    int skip=0;while(skip<n&&sum[skip]!=z*bit)++skip;
    check(z&&skip<n,"pin invariant");
    return dep[bit]->profile[d-lost].count(profile(z,sum,skip,k-bit!=dep[bit]->k));
}
bool restrictNode(const State& s,int d,int *must){
    Mask fixed[2][N]={},seen[2]={},twice[2]={},thrice[2]={};
    for(int i=0;i<n;i++)if(s.occ[0][i]&&s.occ[1][i]){
        for(int e=0;e<2;e++){
            Mask f=~s.occ[1-e][i]&all;
            fixed[e][i]=f;thrice[e]|=twice[e]&f;twice[e]|=seen[e]&f;seen[e]|=f;
        }
    }
    Mask one=seen[0]|seen[1],two=twice[0]|twice[1],three=thrice[0]|thrice[1];
    Mask urgent=0;
    for(int b=0;b<2;b++)if(dep[b]){
        int c=cap[b];Mask g=group[b];
        if(g&((s.paid[c]&one)|(s.paid[c-1]&two)|(s.paid[c-2]&three))){over++;return false;}
        urgent|=s.paid[c-1]&g;
        Mask ask=g&(s.paid[c]|(s.paid[c-1]&one)|(s.paid[c-2]&one));
        while(ask){
            int j=__builtin_ctz(ask);Mask p=1u<<j;ask-=p;
            int a=(s.paid[c]&p)?c:(s.paid[c-1]&p)?c-1:c-2;
            if(!present(s,j,d,a)){
                if(a>=c-1||(two&p)){profilemiss++;return false;}
                urgent|=p;
            }
        }
    }
    for(int i=0;i<n;i++)for(int e=0;e<2;e++)if(urgent&fixed[e][i])must[e]|=1<<i;
    return true;
}
bool rankOK(const State& s,int r){
    int basis[1<<4]={};
    for(int i=s.z-1;i;i--){
        int y=s.word[i]^s.word[0];
        while(y){
            int h=__builtin_ctz(y);
            if(!basis[h]){if(--r<0)return false;basis[h]=y;break;}
            y^=basis[h];
        }
    }
    return true;
}
bool apply(const State& s,int a,int b,int r,const int *must,State& t){
    int x=1<<a,y=1<<b;Mask pattern[4]={};
    int len=0;
    for(int h=0;h<s.z;h++){
        int w=s.word[h],type=((w>>a)&1)+2*((w>>b)&1);
        pattern[type]|=s.pin[h];
        if(type==1)w^=x|y;
        int& j=pos[w];
        if(!j){j=++len;t.word[len-1]=w;t.pin[len-1]=s.pin[h];}
        else t.pin[j-1]|=s.pin[h];
    }
    t.z=len;for(int h=0;h<len;h++)pos[t.word[h]]=0;
    if(!pattern[1]||!pattern[2]||len>(1<<r))return false;
    if((((x|y)&must[0])&&pattern[3])||(((x|y)&must[1])&&pattern[0])){forced++;return false;}
    Mask erase=~(pattern[1]&pattern[2]);
    for(int i=0;i<2;i++)if(dep[i]&&(s.paid[cap[i]]&erase&group[i])){over++;return false;}
    if(r<n-1&&!rankOK(t,r))return false;
    t.paid[0]=all;
    for(int j=1;j<=maxcap;j++)t.paid[j]=s.paid[j]|(s.paid[j-1]&erase);
    memcpy(t.occ,s.occ,sizeof t.occ);
    t.occ[0][a]=pattern[0]|pattern[1]|pattern[2]; t.occ[1][a]=pattern[3];
    t.occ[0][b]=pattern[0]; t.occ[1][b]=pattern[1]|pattern[2]|pattern[3];
    return true;
}
template<int L> struct Cache{
    struct Entry{
        unsigned key[L],chain,d;
        Mass mass;
    };
    vector<unsigned> start;
    Entry* pool;
    int used=0,capacity;
    Cache(int size,int bits):start(1u<<bits),pool(new Entry[size]),capacity(size){}
    ~Cache(){delete[]pool;}
    Mass dfs(const State& s,int d){
        if(s.z==1){
            check(exact||d==budget,"shorter network found");
            if(d!=budget)return {};
            Mass unit;unit.x[0]=1;
            if(output){int col[N];for(int j=0;j<n;j++)col[j]=(s.word[0]>>j)&1;
                output->profile[d].insert(profile(1,col,-1,false));}
            return unit;
        }
        check(d<budget,"failed leaf");
        queries++;
        int col[N]={},ord[N],rename[N];
        for(int i=0;i<s.z;i++)for(int w=s.word[i];w;w&=w-1)col[__builtin_ctz(w)]++;
        // Tie-break via XOR of row colours among incident rows, then old index.
        unsigned tie[N]={};bool refine=false;
        for(int a=0;a<n;a++)if(col[a]&&col[a]!=s.z)
            for(int b=0;b<a;b++)if(col[a]==col[b])refine=true;
        if(refine)for(int i=0;i<s.z;i++){
            unsigned v=1;
            for(int w=s.word[i];w;w&=w-1)v+=unsigned(mixvalue[col[__builtin_ctz(w)]]);
            v=stir(v);
            for(int w=s.word[i];w;w&=w-1)tie[__builtin_ctz(w)]^=v;
        }
        for(int a=0;a<n;a++){
            int j=a;
            while(j){
                int b=ord[j-1];
                if(col[b]>col[a]||(col[b]==col[a]&&tie[b]<=tie[a]))break;
                ord[j]=b;--j;
            }
            ord[j]=a;
        }
        for(int j=0;j<n;j++)rename[ord[j]]=1<<j;
        unsigned key[L]={};
        for(int i=0;i<s.z;i++){
            int y=0;
            for(int w=s.word[i];w;w&=w-1)y+=rename[__builtin_ctz(w)];
            int h=idx[y];key[h/32]|=1u<<(h%32);
        }
        unsigned slot=unsigned(d+1);
        for(unsigned w:key)slot=stir(slot^w);
        slot&=start.size()-1;
        for(unsigned p=start[slot];p;p=pool[p].chain)
            if(pool[p].d==unsigned(d)&&!memcmp(pool[p].key,key,sizeof key))return pool[p].mass;
        int must[2]={};
        if(!restrictNode(s,d,must))return {};
        if(++work%100000==0){
            printf("work=%d alive=%d attempts=%lld seconds=%.2f\n",work,alive,pairs,(clock()-stage_start)/double(CLOCKS_PER_SEC));fflush(stdout);
        }
        check(work<=workLimit&&((work%1024)||clock()<maxSec*double(CLOCKS_PER_SEC)),"stage limit");
        State child;Mass total;
        for(int b=n-1;b>0;b--)if(col[b]&&col[b]<s.z)
            for(int a=b-1;a>=0;a--)if(col[a]&&col[a]<s.z){
                pairs++;
                if(apply(s,a,b,budget-d-1,must,child))total.add(dfs(child,d+1));
            }
        if(total.any()){
            alive++;
            if(output)output->profile[d].insert(profile(s.z,col,-1,false));
        }
        check(++used<capacity,"cache limit");
        Entry& item=pool[used];memcpy(item.key,key,sizeof key);
        item.d=d;item.chain=start[slot];item.mass=total;start[slot]=used;
        return total;
    }
};
template<int L>void run(int width,int ones,int gates,Base *zero,Base *one,Base* save,int size,int bits,bool near=false){
    n=width;k=ones;budget=gates;dep[0]=zero;dep[1]=one;output=save;exact=near;
    if(output){output->n=n;output->k=k;output->budget=budget;}
    maxcap=0;work=alive=0;pairs=queries=over=profilemiss=forced=0;stage_start=clock();
    all=(1u<<(2*n))-1;
    for(int b=0;b<2;b++){
        group[b]=((1u<<n)-1)<<(n*b);
        if(dep[b]){
            check(dep[b]->n==n-1&&min(k-b,n-1-k+b)==dep[b]->k&&dep[b]->count()>0,"dependency");
            cap[b]=budget-dep[b]->budget;
            check(cap[b]>=2&&cap[b]<=6,"cap");maxcap=max(maxcap,cap[b]);
        }
    }
    State s={};s.paid[0]=all;
    for(int w=0;w<(1<<n);w++)if(__builtin_popcount(w)==k){
        int j=s.z++;idx[w]=j;s.word[j]=w;
        s.pin[j]=((w<<n)|(((1<<n)-1)^w));
        for(int i=0;i<n;i++)s.occ[(w>>i)&1][i]|=s.pin[j];
    }
    check(s.z<=W&&s.z<=L*32,"array bound");
    printf("BEGIN %d %d %d capacity=%d bytes=%llu\n",n,k,budget,size,1ULL*size*sizeof(typename Cache<L>::Entry)+4ULL*(1u<<bits));fflush(stdout);
    Cache<L> memo(size,bits);
    Mass t=memo.dfs(s,0);check(t.any(),"no network");
    printf("DONE %d %d %d P=",n,k,budget);t.print();
    printf(" work=%d alive=%d attempts=%lld queries=%lld over=%lld profilemiss=%lld forced=%lld profiles=%d seconds=%.3f\n",
        work,alive,pairs,queries,over,profilemiss,forced,save?save->count():0,(clock()-stage_start)/double(CLOCKS_PER_SEC));fflush(stdout);
}
int main(int argc,char** argv){
    check(argc==3||(argc==4&&!strcmp(argv[3],"kernels")),"arguments: seconds nodes [kernels]");maxSec=atoi(argv[1]);workLimit=atoi(argv[2]);
    check(maxSec>0&&maxSec<=1500&&workLimit>0&&workLimit<=5000000,"range");
    for(int i=0;i<=W;i++)mixvalue[i]=int(stir(112357u+i));
    Base a,b,c,d;
    run<2>(7,3,11,nullptr,nullptr,&a,60000,16);
    run<2>(8,3,13,&a,nullptr,&b,100000,17);
    run<3>(8,4,14,&a,&a,&c,100000,17);
    run<4>(9,4,17,&c,&b,&d,250000,18);
    if(argc==3){
        run<8>(10,5,21,&d,&d,nullptr,min(workLimit+2,5000000),22,true);
    }else{
        Base e,f,g,h;
        run<3>(9,3,15,&b,nullptr,&e,250000,18);
        run<4>(10,3,17,&e,nullptr,&f,400000,19);
        run<7>(10,4,20,&d,&e,&g,600000,20);
        run<8>(10,5,20,&d,&d,&h,300000,19);
        run<15>(11,5,23,&h,&g,nullptr,700000,20);
        run<11>(11,4,23,&g,&f,nullptr,min(workLimit+2,5000000),22);
    }
}

