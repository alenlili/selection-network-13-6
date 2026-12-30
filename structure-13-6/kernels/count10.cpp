#include <ctime>
// Fixed-point counts by partitioning according to the least minimal edge orbit.
// Single worker, C++14, no external libraries. See fast.py for the local protocol.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <limits>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using std::array;
using std::vector;
using std::uint32_t;
using std::uint64_t;
using std::uint8_t;
using std::uint16_t;
using U = uint64_t;
static void check(bool ok, const char *what) {
    if (!ok) throw std::runtime_error(what);
}

// Counts in this process never exceed (2 * binom(14,2))^40 < 10^91.
// The driver handles all factorials, division and averaging in Python.
struct Big {
    static const unsigned B=1000000000, W=11;
    unsigned short len;
    uint32_t a[W];
    explicit Big(U val=0): len(0), a{} {
        while (val) {a[len++]=uint32_t(val%B); val/=B;}
    }
    Big& operator+=(const Big& y) {
        unsigned s=std::max(len,y.len), carry=0;
        for(unsigned i=0;i<s;++i) {
            uint32_t z=(i<len?a[i]:0)+(i<y.len?y.a[i]:0)+carry;
            carry=z>=B;
            a[i]=carry?z-B:z;
        }
        len=s;
        if(carry){check(len<W,"overflow");a[len++]=1;}
        return *this;
    }
    Big& operator-=(const Big& y) {
        check(y.len<=len,"negative mass");
        int borrow=0;
        for(unsigned i=0;i<len;i++) {
            int z=int(a[i])-(i<y.len?int(y.a[i]):0)-borrow;
            borrow=z<0;
            a[i]=borrow?z+B:z;
        }
        check(!borrow,"negative difference");
        while(len&&!a[len-1])--len;
        return *this;
    }
    void emit() const {
        if(!len){std::puts("0");return;}
        std::printf("%u",a[len-1]);
        for(int j=len-2;j>=0;--j) std::printf("%09u",a[j]);
        std::puts("");
    }
};

constexpr int N=14;
using Perm=array<uint8_t,N>;
constexpr U TOP=U(1)<<63, UNKNOWN=~U(0);
int n,k,m,root;
Perm identity;
U idcode;
struct Edge {
    uint32_t v, next;
    U code;
    int a() const {return (code>>56)&15;}
    int b() const {return (code>>60)&15;}
    int move(int i) const {return (code>>(4*i))&15;}
};
struct Node {
    U value=UNKNOWN;
    uint32_t head=0;
    uint16_t active=0;
    uint8_t depth=255, done=0;
};
vector<Node> graph;
vector<Edge> arcs(1);
vector<Big> wide;
U store(const Big& b){
    if(b.len<=2)return U(b.a[0])+U(Big::B)*(b.len==2?b.a[1]:0);
    wide.push_back(b);
    return TOP|(wide.size()-1);
}
Big restore(U value){
    check(value!=UNKNOWN,"absent value");
    return value&TOP ? wide.at(value^TOP):Big(value);
}
int tag(int a,int b){return 16*std::min(a,b)+std::max(a,b);}
U pack(const Perm& s){
    U t=0;
    for(int i=n-1;i>=0;--i)t=(t<<4)|s[i];
    return t;
}
bool isperm(const Perm& s){
    unsigned t=0;
    for(int i=0;i<n;++i){
        if(s[i]>=n)return false;
        t|=1u<<s[i];
    }
    return t==(1u<<n)-1;
}
uint32_t findgate(int u,int x,int y){
    int key=tag(x,y);
    for(uint32_t it=graph[u].head;it;it=arcs[it].next)
        if(tag(arcs[it].a(),arcs[it].b())==key) return it;
    return 0;
}

Big walk(int u,int depth){
    Node& node=graph.at(u);
    check(depth<=m,"depth");
    if(node.done){
        check(node.depth==depth,"inconsistent levels");
        return restore(node.value);
    }
    check(node.depth==255,"cycle");
    node.depth=uint8_t(depth);
    check((node.head==0)==(depth==m),"leaf depth");
    Big paths(node.head?0:1);
    bool used[256]={};
    for(uint32_t e=node.head;e;e=arcs[e].next){
        const Edge& a=arcs[e];
        int key=tag(a.a(),a.b());
        check(!used[key],"repeated wire pair");used[key]=true;
        paths+=walk(a.v,depth+1);
        unsigned mask=(1u<<a.a())|(1u<<a.b());
        for(int i=0;i<n;i++)if((graph[a.v].active>>a.move(i))&1)mask|=1u<<i;
        check(!node.active||node.active==mask,"inconsistent active support");
        node.active=uint16_t(mask);
    }
    node.done=1;
    node.value=store(paths);
    return paths;
}

int fields(const char* buf,int* w,int cap){
    const char* s=buf; int j=0;
    for(;;){
        while(*s==' '||*s=='\r'||*s=='\n'||*s=='\t')++s;
        if(!*s)return j;
        check(j<cap&&'0'<=*s&&*s<='9',"invalid field");
        int x=0;
        do{
            check(x<=100000000,"integer too large");
            x=x*10+(*s++-'0');
        }while('0'<=*s&&*s<='9');
        w[j++]=x;
    }
}
void load(const char* path){
    FILE* f=std::fopen(path,"rb");check(f,"open graph");
    char buf[512];int w[4+N];
    check(std::fgets(buf,sizeof buf,f)&&fields(buf,w,4)==4,"header");
    n=w[0];k=w[1];m=w[2];root=w[3];
    check(n>=2&&n<=N&&k>0&&k<n&&m>0&&m<=40,"parameters");
    for(int i=0;i<n;++i)identity[i]=i;
    idcode=pack(identity);
    check(n==10&&k==5&&m==21&&root>0&&root<3000000,"wrong horizon");
    graph.resize(root+1);
    long pos=std::ftell(f);check(pos>=0&&!std::fseek(f,0,SEEK_END),"size");
    long size=std::ftell(f)-pos-root;
    check(size>0&&size%10==0&&size<114000000&&!std::fseek(f,pos,SEEK_SET),"binary size");
    arcs.reserve(size/10+1);
    for(int u=1;u<=root;++u){
        int cnt=std::fgetc(f);check(cnt>0&&cnt<=45,"edge count");
        for(int j=0;j<cnt;j++){
            unsigned char buf[10];check(std::fread(buf,1,10,f)==10,"edge");
            uint32_t v;std::memcpy(&v,buf,4);check(v<unsigned(u),"postorder");
            int a=buf[4]>>4,b=buf[4]&15;check(a<b&&b<n,"endpoints");
            Perm p{};
            for(int i=0;i<10;++i)p[i]=(buf[5+i/2]>>(4*(1-i%2)))&15;
            check(isperm(p),"permutation");
            U code=pack(p)|(U(a)<<56)|(U(b)<<60);
            arcs.push_back({v,graph[u].head,code});
            graph[u].head=uint32_t(arcs.size()-1);
        }
    }
    check(std::fgetc(f)==EOF,"trailing bytes");
    check(std::feof(f)&&!std::ferror(f)&&!std::fclose(f),"graph read");
    Big paths=walk(root,0);
    for(Node& t:graph){
        check(t.done,"unreachable node or gap in ids");
        t.value=UNKNOWN;
    }
    wide.clear();
    std::printf("%d %d %d %d %u %u ",n,k,m,root,unsigned(graph.size()),unsigned(arcs.size()-1));
    paths.emit();std::fflush(stdout);
}

struct Key{
    int u;
    U code;
    bool operator==(const Key& y) const{return u==y.u&&code==y.code;}
};
struct Hash{
    size_t operator()(const Key& key)const{
        U x=key.code+U(key.u)*0x9e3779b97f4a7c15ULL;
        x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;
        return size_t(x^(x>>32));
    }
};
std::unordered_map<Key,U,Hash> cache;
U memo_id=0,calls=0,marks=0;
Big fixed(int u,const Perm& sigma,bool thread);

// slot[i] is the coordinate before the first marked orbit, or 255 if unavailable.
// Return mass of completions having some minimal orbit inside the allowed set
// whose least old pair is greater than floor. Every nonempty contribution chooses
// that least orbit, peels it, and excludes all smaller still-eligible orbits.
template<bool trivial>
Big some(int u,const Perm& sigma,const Perm& slot,int floor,int ceiling,bool thread){
    Big ans;
    for(uint32_t it=graph[u].head;it;it=arcs[it].next){
        const Edge& first=arcs[it];
        int x=first.a(), y=first.b();
        if(slot[x]==255||slot[y]==255)continue;
        int key=tag(slot[x],slot[y]);
        if(key<=floor||key>=ceiling)continue;
        int v;
        Perm nextSlot{},nextSig=identity;
        if(trivial){
            v=int(first.v);
            for(int z=0;z<n;z++)nextSlot[first.move(z)]=(z==x||z==y)?255:slot[z];
        } else {
            int a=x,b=y,l=0;
            int left[N],right[N];
            unsigned mask=0;
            bool good=true;
            do{
                unsigned pairMask=(1u<<a)|(1u<<b);
                check(slot[a]!=255&&slot[b]!=255,"noninvariant slots");
                if((mask&pairMask)||tag(slot[a],slot[b])<key){good=false;break;}
                mask|=pairMask;
                left[l]=a;right[l]=b;++l;
                a=sigma[a];b=sigma[b];
            }while(!((a==x&&b==y)||(a==y&&b==x)));
            if(!good||(thread&&a!=x))continue;
            Perm pos=identity, action=sigma;
            v=u;
            for(int j=0;j<l;j++){
                uint32_t ei=j?findgate(v,pos[left[j]],pos[right[j]]):it;
                if(!ei){good=false;break;}
                const Edge& e=arcs[ei];
                if(pos[left[j]]!=e.a())std::swap(left[j],right[j]);
                for(int z=0;z<n;z++)pos[z]=e.move(pos[z]);
                v=e.v;
            }
            if(!good)continue;
            for(int j=0;j<l;j++){
                action[left[j]]=left[(j+1)%l];action[right[j]]=right[(j+1)%l];
            }
            for(int z=0;z<n;z++){
                nextSlot[pos[z]]=(mask>>z)&1?255:slot[z];
                if((graph[v].active>>pos[z])&1)nextSig[pos[z]]=pos[action[z]];
            }
            check(isperm(nextSig),"bad transported symmetry");
        }
        ++marks;
        Big term=fixed(v,nextSig,thread);
        if(term.len&&graph[v].head){
            // Only earlier old-old orbits can pre-empt this chosen orbit.
            if(trivial||pack(nextSig)==idcode)
                term-=some<true>(v,nextSig,nextSlot,floor,key,thread);
            else term-=some<false>(v,nextSig,nextSlot,floor,key,thread);
        }
        ans+=term;
        if(thread)ans+=term;
    }
    return ans;
}

Big fixed(int u,const Perm& sigma,bool thread){
    ++calls;if((calls&1048575u)==0&&std::clock()>350*CLOCKS_PER_SEC)throw std::runtime_error("timeout");
    const U code=pack(sigma);
    Node &node=graph[u];
    if(!node.head)return Big(1);
    if(code==idcode){
        if(node.value==UNKNOWN){
            Big v=some<true>(u,sigma,identity,-1,256,false);
            node.value=store(v);++memo_id;
        }
        Big v=restore(node.value);
        if(thread)for(int j=node.depth;j<m;++j){Big copy=v;v+=copy;}
        return v;
    }
    Key key{u,code|(thread?TOP:0)};
    auto hit=cache.find(key);
    if(hit!=cache.end())return restore(hit->second);
    Big ans=some<false>(u,sigma,identity,-1,256,thread);
    check(cache.size()<1400000,"action cache cap");cache.emplace(key,store(ans));
    return ans;
}

void handle(const char* line){
    int w[3+N];
    if(line[0]=='S'){
        std::cout << memo_id << ' ' << cache.size() << ' ' << wide.size()
                  << ' ' << calls << ' ' << marks << std::endl;
        return;
    }
    int argc=fields(line+1,w,3+N);
    check(argc>0&&w[0]<int(graph.size()),"node index");
    int u=w[0];
    if(line[0]=='N'){
        std::printf("%u",unsigned(graph[u].active));
        for(uint32_t i=graph[u].head;i;i=arcs[i].next){
            const Edge& e=arcs[i];
            std::printf(" %u %d %d",e.v,e.a(),e.b());
            for(int j=0;j<n;++j)std::printf(" %d",e.move(j));
        }
        std::puts("");return;
    }
    check(line[0]=='F'&&argc==3+n&&w[1]<2&&w[2]<(1<<n),"fixed query");
    bool thread=w[1]!=0;
    Perm sigma{},slot=identity;
    for(int i=0;i<n;i++){
        check(w[3+i]<n,"permutation range");
        sigma[i]=w[3+i];
        if(!((w[2]>>i)&1))slot[i]=255;
    }
    check(isperm(sigma),"permutation");
    for(int i=0;i<n;i++){
        check((slot[i]==255)==(slot[sigma[i]]==255),"forbidden set");
        check((graph[u].active>>i&1)||sigma[i]==i,"frozen port");
    }
    Big answer=fixed(u,sigma,thread);
    if(w[2]&&answer.len){
        if(pack(sigma)==idcode)answer-=some<true>(u,sigma,slot,-1,256,thread);
        else answer-=some<false>(u,sigma,slot,-1,256,thread);
    }
    answer.emit();
}

#ifndef COUNTER_LIBRARY
int main(int argc,char** argv){
    try{
        check(argc==2,"usage: counter graph");
        load(argv[1]);
        char buf[512];
        while(std::fgets(buf,sizeof buf,stdin)){
            if(buf[0]=='Q')break;
            handle(buf);
            check(!std::fflush(stdout),"write");
        }
        return 0;
    }catch(const std::exception& e){
        std::fprintf(stderr,"counter: %s\n",e.what());return 2;
    }
}
#endif
