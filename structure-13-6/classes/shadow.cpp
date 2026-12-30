// Count all normalized suffix words after min chain 01 02 03.
// Uses only the audited 12/6/26 base graph, not the candidate 13-wire graph.
#define COUNTER_LIBRARY
#include "counter.cpp"
#include <bitset>
#include <memory>

struct Ordinary{
    std::bitset<4096> rows;
    unsigned zeros=0,ones=0;
    bool ready=false;
    Big paths;
};
vector<Ordinary> ordinary;
struct LUT{
    uint16_t bottom[64],top[64];
    unsigned gate,drop;
    unsigned eval(unsigned x)const{
        if((x&gate)==drop)x^=gate;
        return bottom[x&63]|top[x>>6];
    }
};
vector<LUT> lut;
void setup(){
    ordinary.resize(graph.size());lut.resize(arcs.size());
    for(size_t i=1;i<arcs.size();++i){
        const Edge& e=arcs[i];
        LUT& l=lut[i];l.drop=1u<<e.a();l.gate=l.drop|(1u<<e.b());
        for(int x=0;x<64;++x){
            l.bottom[x]=l.top[x]=0;
            for(int j=0;j<6;++j)if(x>>j&1){
                l.bottom[x]|=1u<<e.move(j);l.top[x]|=1u<<e.move(j+6);
            }
        }
    }
    auto &r=ordinary[root];
    for(int z=0;z<4096;++z)if(__builtin_popcount(z)==6)r.rows.set(z);
    r.ready=true;
    for(int depth=0;depth<=26;depth++)for(int u=0;u<int(graph.size());u++){
        if(graph[u].depth!=depth)continue;
        Ordinary &a=ordinary[u];
        check(a.ready&&a.rows.any(),"unreached ordinary node");
        a.zeros=a.ones=4095;
        for(int z=0;z<4096;++z)if(a.rows.test(z)){a.ones&=z;a.zeros&=~z;}
        for(uint32_t j=graph[u].head;j;j=arcs[j].next){
            Ordinary& b=ordinary[arcs[j].v];
            std::bitset<4096> moved;
            for(int z=0;z<4096;++z)if(a.rows.test(z))moved.set(lut[j].eval(z));
            if(b.ready)check(b.rows==moved,"ordinary image");
            else{b.rows=moved;b.ready=true;}
        }
    }
    for(int depth=26;depth>=0;depth--)for(int u=0;u<int(graph.size());u++){
        if(graph[u].depth!=depth)continue;
        if(depth==26)ordinary[u].paths=Big(1);
        else for(uint32_t j=graph[u].head;j;j=arcs[j].next)
            ordinary[u].paths+=ordinary[arcs[j].v].paths;
    }
}
struct Extra{
    uint16_t X[36];
    int len=0;
};
struct Memo{
    int node=-1;
    Extra set;
    Big value;
};
std::unique_ptr<Memo[]> storage;
unsigned cacheMask;
U expanded[2]={},hit[2]={},merged=0,impossible=0;
unsigned hashcode(const Extra& z,unsigned key){
    unsigned h=key*0x9e3779b9u;
    for(int i=0;i<z.len;i++)h=(h^z.X[i])*16777619u;
    h^=h>>16;h*=0x7feb352du;h^=h>>15;
    return h;
}
Big solve(int u,const Extra& z,bool injected){
    const Ordinary &base=ordinary[u];
    bool inside=injected;
    unsigned common=4095,any=0;
    for(int j=0;j<z.len;++j){
        unsigned x=z.X[j];
        common&=x;any|=x;
        if(inside&&!base.rows.test(x))inside=false;
    }
    if(inside){++merged;return base.paths;}
    // A frozen ordinary zero cannot be repaired. A missing ordinary one
    // needs the sole injection, on that column, for every exceptional row.
    unsigned must=base.ones&~common;
    if((base.zeros&any)||(must&&(injected||(must&any)||(must&(must-1))))){
        ++impossible;return Big();
    }
    int key=u*2+injected;
    Memo& saved=storage[hashcode(z,key)&cacheMask];
    if(saved.node==key&&saved.set.len==z.len&&
       std::equal(z.X,z.X+z.len,saved.set.X)){++hit[injected];return saved.value;}
    ++expanded[injected];
    Big total;
    if(!injected){
        // Contact with the continuing minimum; all ordinary rows pass unchanged.
        unsigned sites=must?must:(4095u&~any);
        for(unsigned r=sites;r;r&=r-1){
            unsigned bit=r&-r;
            Extra raised=z;
            for(int j=0;j<raised.len;j++)raised.X[j]|=bit;
            total+=solve(u,raised,true);
        }
    }
    for(uint32_t ei=graph[u].head;ei;ei=arcs[ei].next){
        const LUT& t=lut[ei];Extra next{};
        for(int j=0;j<z.len;j++)next.X[j]=uint16_t(t.eval(z.X[j]));
        std::sort(next.X,next.X+z.len);
        next.len=int(std::unique(next.X,next.X+z.len)-next.X);
        total+=solve(arcs[ei].v,next,injected);
    }
    saved.node=key;saved.set=z;saved.value=total;
    return total;
}
int main(int argc,char** argv){
    try{
        check(argc==3,"usage: shadow old6.graph cachebits");
        load(argv[1]);check(n==12&&k==6&&m==26,"ordinary problem");
        int bits=std::atoi(argv[2]);
        check(bits>=8&&bits<=20,"cache bits");
        cacheMask=(1u<<bits)-1;
        storage.reset(new Memo[1u<<bits]);
        setup();
        Extra z{};
        for(int x=0;x<4096;x++)if((x&7)==7&&__builtin_popcount(x)==5)z.X[z.len++]=x;
        check(z.len==36,"extra rows");
        Big P=solve(root,z,false);
        std::cout<<"expanded "<<expanded[0]<<' '<<expanded[1]<<" hit "
            <<hit[0]<<' '<<hit[1]<<" merged "<<merged<<" impossible "<<impossible<<std::endl;
        std::printf("P_star ");P.emit();return 0;
    }catch(const std::exception& e){
        std::fprintf(stderr,"shadow: %s\n",e.what());return 2;
    }
}
