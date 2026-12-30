// Independent path counts. Baseline is the L1-derived complete 12/5 graph.
// No production H4 tables or code, no commutation bans, no short-prefix rule.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <cstring>
#include <vector>
using namespace std;
using W=uint16_t;
using U=unsigned long long;
const int ROOT=153320,N=12;
void need(bool v,const char* msg){if(!v){fprintf(stderr,"STOP %s\n",msg);exit(1);}}
double sec(){return clock()/double(CLOCKS_PER_SEC);}
struct Nat{
    unsigned x[3]={};
    void add(const Nat& b){
        unsigned c=0;
        for(int i=0;i<3;i++){unsigned t=x[i]+b.x[i]+c;c=t>=1000000000;x[i]=t-c*1000000000;}
        need(!c,"overflow");
    }
    void show()const{int i=2;while(i&&!x[i])--i;printf("%u",x[i]);while(i)printf("%09u",x[--i]);}
};
struct Edge{
    int v;W a,b,p[12];
    int map(int z)const{
        if((z&(a|b))==a)z^=a|b;
        int y=0;while(z){y|=p[__builtin_ctz(z)];z&=z-1;}
        return y;
    }
};
int idx[4096],row[792];
struct Set{
    unsigned x[25]={};
    bool has(int w)const{return (x[idx[w]>>5]>>(idx[w]&31))&1;}
    void mark(int w){x[idx[w]>>5]|=1u<<(idx[w]&31);}
};
struct Node{
    Set some,all;
    int zero,depth=-1;
    Nat ways;
} G[ROOT+1];
vector<Edge> e;
unsigned start[ROOT+2];
void init(const char* path){
    FILE* f=fopen(path,"rb");need(f,"open");
    int n,k,m,root;
    need(fscanf(f,"%d%d%d%d",&n,&k,&m,&root)==4&&n==N&&k==5&&m==26&&root==ROOT,"header");
    int last=0;
    e.reserve(962001);
    while(true){
        int u,v,a,b;int got=fscanf(f,"%d%d%d%d",&u,&v,&a,&b);
        if(got==EOF)break;
        need(got==4&&u>=1&&u>=last&&u<=last+1&&u<=ROOT&&0<=v&&v<u&&0<=a&&a<b&&b<12,"record");
        if(u>last)start[last=u]=e.size();
        Edge t={v,W(1<<a),W(1<<b),{}};
        int used=0;
        for(auto& x:t.p){int j;need(fscanf(f,"%d",&j)==1&&j>=0&&j<12,"perm");used|=(x=1<<j);}
        need(used==4095&&e.size()<962001,"bijection");
        e.push_back(t);
    }
    need(!ferror(f)&&feof(f)&&!fclose(f)&&last==ROOT&&e.size()==962001,"complete file");
    start[ROOT+1]=e.size();
    int r=0;
    for(int z=0;z<4096;z++)if(__builtin_popcount(z)==5){idx[z]=r;row[r++]=z;}
    need(r==792,"layer");
    vector<Set> X(ROOT+1);
    for(int z:row)X[ROOT].mark(z);
    G[ROOT].depth=0;
    for(int u=ROOT;u>=0;--u){
        int z[792],c=0,used=0;
        for(int w:row)if(X[u].has(w)){used|=w;z[c++]=w;}
        G[u].zero=4095^used;
        need(G[u].depth>=0&&G[u].depth<=26&&((u==0)==(G[u].depth==26))&&c&&((u==0)==(c==1)),"levels");
        bool seen[4096]={};
        for(unsigned i=start[u];i<start[u+1];i++){
            const Edge& t=e[i];int bits=t.a|t.b,flags=0;
            need(!seen[bits],"duplicate");seen[bits]=true;
            Set y;
            for(int j=0;j<c;j++){
                if((z[j]&bits)==t.a)flags|=1;
                if((z[j]&bits)==t.b)flags|=2;
                y.mark(t.map(z[j]));
            }
            if(G[t.v].depth<0){G[t.v].depth=G[u].depth+1;X[t.v]=y;}
            need(flags==3&&G[t.v].depth==G[u].depth+1&&!memcmp(&y,&X[t.v],sizeof y),"edge image");
        }
    }
    G[0].some=G[0].all=X[0];G[0].ways.x[0]=1;
    // Universal and existential acceptance computed on every weight-five word.
    for(int u=1;u<=ROOT;u++){
        auto& a=G[u];
        for(unsigned h=start[u];h<start[u+1];h++)a.ways.add(G[e[h].v].ways);
        for(int w:row){
            if(w&a.zero)continue; // fixed zero can never be used again
            bool exist=false,every=true;
            for(unsigned h=start[u];h<start[u+1]&&(!exist||every);h++){
                const auto& t=e[h];int b=t.map(w);
                exist|=G[t.v].some.has(b);every&=G[t.v].all.has(b);
            }
            if(exist)a.some.mark(w);
            if(every)a.all.mark(w);
            need(!X[u].has(w)||every,"baseline row");
        }
    }
    printf("BASE nodes=%d edges=%u P=",ROOT+1,unsigned(e.size()));G[ROOT].ways.show();printf(" sec=%.2f\n",sec());fflush(stdout);
}
// Each row encodes the original weight-5 or weight-6 word, bit 12 flags
// a weight-5 word. Weight-6 rows require a last contact.
struct State{
    int size;
    W rows[512];
    void reset(){size=0;}
    void put(int w){need(size<512,"state bound");rows[size++]=w;}
    void order(){sort(rows,rows+size);size=int(unique(rows,rows+size)-rows);}
};
struct Record{unsigned u,count;Nat ways;};
template<unsigned N>struct Memo{
    struct Cell{Record r;W key[N];};
    vector<Cell> v;
    void init(int bits){v.resize(1u<<bits);}
    bool lookup(unsigned u,const State& s,unsigned h,Nat& result,bool write){
        auto& cell=v[h&(v.size()-1)];
        if(write){
            cell.r={u,unsigned(s.size),result};memcpy(cell.key,s.rows,2*s.size);
        }else if(cell.r.u==u&&cell.r.count==unsigned(s.size)&&!memcmp(cell.key,s.rows,2*s.size)){
            result=cell.r.ways;return true;
        }
        return false;
    }
};
Memo<8> small;Memo<24> medium;Memo<64> large;Memo<192> huge;
bool memo(int u,const State& s,unsigned h,Nat& result,bool write){
    if(s.size<=8)return small.lookup(u,s,h,result,write);
    if(s.size<=24)return medium.lookup(u,s,h,result,write);
    if(s.size<=64)return large.lookup(u,s,h,result,write);
    if(s.size<=192)return huge.lookup(u,s,h,result,write);
    return false;
}
int expanded,cap,clockLimit,early,hit,contact;U edges;
Nat solve(int u,const State& s){
    const Node& g=G[u];
    if(!s.size)return g.ways;
    unsigned tag=unsigned(u)+1,common=4095,forced=0;
    int yn=0;
    for(int j=0;j<s.size;j++){
        int z=s.rows[j];
        if(z<4096){++yn;common&=z;forced|=z&g.zero;}
        tag=(tag^z)*0x9e3779b1u;tag^=tag>>15;
    }
    if(forced&&((forced&(forced-1))||!(forced&common))){early++;return {};}
    if(forced)common=forced;
    tag^=tag>>16;tag*=0xb5297a4du;tag^=tag>>15;
    Nat answer;
    if(memo(u,s,tag,answer,false)){hit++;return answer;}
    if(++expanded%1000000==0){
        printf("work=%d hit=%d edges=%llu sec=%.1f\n",expanded,hit,edges,sec());fflush(stdout);
    }
    need(expanded<=cap&&((expanded%4096)||sec()<=clockLimit),"search cap");
    State t;
    if(yn)for(unsigned q=common;q;q&=q-1){
        int bit=q&-q;
        bool ok=true;t.reset();
        for(int j=0;j<yn;j++){
            int w=s.rows[j]^bit;
            if(!g.some.has(w)){ok=false;break;}
            if(!g.all.has(w))t.put(w|4096);
        }
        if(!ok)continue;
        for(int j=yn;j<s.size;j++)t.put(s.rows[j]);
        t.order();contact++;
        answer.add(solve(u,t));
    }
    for(unsigned j=start[u];j<start[u+1];j++){
        edges++;
        const Edge& a=e[j];const Node& b=G[a.v];
        t.reset();bool ok=true;
        for(int l=yn;l<s.size;l++){
            int w=a.map(s.rows[l]^4096);
            if(!b.some.has(w)){ok=false;break;}
            if(!b.all.has(w))t.put(w|4096);
        }
        if(!ok)continue;
        for(int l=0;l<yn;l++)t.put(a.map(s.rows[l]));
        t.order();answer.add(solve(a.v,t));
    }
    memo(u,s,tag,answer,true);
    return answer;
}
using Net=vector<pair<int,int>>;
Net tree(int code){
    Net g={{0,12}};
    if(code/10==4)g.emplace_back(3,1);
    g.emplace_back(1,12);
    if(code==32)g.emplace_back(3,2);
    if(code==42)g.emplace_back(4,2);
    if(code==33){g.emplace_back(4,3);g.emplace_back(3,2);}
    if(code==43){g.emplace_back(5,4);g.emplace_back(4,2);}
    g.emplace_back(2,12);
    return g;
}
void count(int code){
    auto g=tree(code);int u=ROOT,p[13];for(int j=0;j<13;j++)p[j]=j;
    for(auto x:g)if(x.second!=12){
        int a=x.first,b=x.second;bool ok=false;
        for(unsigned j=start[u];j<start[u+1];j++){
            const auto& t=e[j];
            if((t.a|t.b)!=((1<<p[a])|(1<<p[b])))continue;
            if(t.a!=(1<<p[a]))swap(p[a],p[b]);
            for(int i=0;i<12;i++)p[i]=__builtin_ctz(t.p[p[i]]);
            ok=true;u=t.v;break;
        }
        need(ok,"unavailable ordinary prefix");
    }
    int seen[8192]={};
    for(int x=0;x<8192;x++)if(__builtin_popcount(x)==6){
        int w=x;
        for(auto ab:g){
            int a=1<<ab.first,b=1<<ab.second;
            if((w&(a|b))==a)w^=a|b;
        }
        int v=0;
        for(int i=0;i<13;i++)if(w&(1<<i))v|=1<<p[i];
        seen[v]=1;
    }
    int total=0,yn=0;State s;s.reset();
    for(int j=0;j<8192;j++)if(seen[j]){
        total++;
        if(j<4096){yn++;s.put(j);}
        else{
            need(G[u].some.has(j&4095),"initial impossible row");
            if(!G[u].all.has(j&4095))s.put(j);
        }
    }
    need(yn>0,"no final contact");printf("START %d u=%d cut=%d Y=%d other=%d\n",code,u,total,yn,s.size-yn);fflush(stdout);
    expanded=early=hit=contact=0;edges=0;
    Nat mass=solve(u,s);
    printf("DONE %d P=",code);mass.show();
    printf(" expanded=%d hit=%d edges=%llu early=%d contacts=%d sec=%.2f\n",expanded,hit,edges,early,contact,sec());fflush(stdout);
}
int main(int argc,char** argv){
    need(argc>=5,"from5.graph expansions seconds codes...");
    cap=atoi(argv[2]);clockLimit=atoi(argv[3]);
    need(cap>0&&cap<=80000000&&clockLimit>0&&clockLimit<=1800,"limits");
    init(argv[1]);small.init(21);medium.init(20);large.init(18);huge.init(16);
    for(int i=4;i<argc;i++){
        int c=atoi(argv[i]);need(c==32||c==33||c==41||c==42||c==43,"case");count(c);
    }
}
