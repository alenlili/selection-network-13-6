// Filter any complete graph of viable suffixes by existence of a raw-input
// path along one polarity of length >=4. The fixed prefix is supplied literally.
#define COUNTER_LIBRARY
#include "counter.cpp"
#include <sstream>
namespace pathcut {
int pol=0,live=0,edges=0;
FILE *out=nullptr;
constexpr unsigned DONE=1u<<26;
struct Span{
    uint8_t lo[13]{},hi[13]{};
    bool ready=false;
};
vector<Span> span;
std::unordered_map<U,int> visits;
int after(const Edge&e,int x){
    return e.move(x==e.a()||x==e.b()?(pol?e.b():e.a()):x);
}
void range(int u){
    Span& t=span[u];if(t.ready)return;
    if(graph[u].head)std::fill(t.lo,t.lo+13,255);
    for(unsigned it=graph[u].head;it;it=arcs[it].next){
        const Edge& e=arcs[it];
        range(e.v);const Span& next=span[e.v];
        for(int j=0;j<13;++j){
            int x=after(e,j),used=j==e.a()||j==e.b();
            t.lo[j]=std::min<int>(t.lo[j],next.lo[x]+used);
            t.hi[j]=std::max<int>(t.hi[j],next.hi[x]+used);
        }
    }
    t.ready=true;
}
void emit(int u,int v,const Edge&e){
    check(++edges<=12000000,"edge cap");
    char row[96];
    int len=std::sprintf(row,"%d %d %d %d",u,v,e.a(),e.b());
    for(int j=0;j<13;++j){
        int t=e.move(j);row[len++]=' ';if(t>=10)row[len++]='1';
        row[len++]=char('0'+t%10);
    }
    row[len++]='\n';
    check(std::fwrite(row,1,len,out)==unsigned(len),"write");
}
void track(unsigned &state,int u,int j,int need){
    if(state==DONE||need>span[u].hi[j])return;
    if(need<=span[u].lo[j]){state=DONE;return;}
    // All optimal completions use exactly the active slots, so a length of
    // one step is either guaranteed everywhere or impossible everywhere.
    check(need>=2 && need<=4,"ambiguous 1");
    int shift=2*j;unsigned code=unsigned(5-need);
    if(code>((state>>shift)&3))state=(state&~(3u<<shift))|(code<<shift);
}
int go(int u,unsigned state){
    if(!state)return -1;
    if(!graph[u].head){check(state==DONE,"terminal");return 0;}
    U key=(U(u)<<27)|state;
    auto it=visits.find(key);if(it!=visits.end())return it->second;
    check(visits.size()<2300000,"state cap");
    int id=-1;
    for(unsigned t=graph[u].head;t;t=arcs[t].next){
        const Edge&e=arcs[t];
        unsigned dst=state==DONE?DONE:0;
        if(!dst)for(unsigned s=state;s;){
            int j=__builtin_ctz(s)/2;
            unsigned code=(s>>(2*j))&3;
            s&=~(3u<<(2*j));
            track(dst,e.v,after(e,j),5-int(code)-(j==e.a()||j==e.b()));
            if(dst==DONE)break;
        }
        int v=go(e.v,dst);
        if(v<0)continue;
        if(id<0)id=++live;
        emit(id,v,e);
    }
    visits.emplace(key,id);
    return id;
}
unsigned initial(const char*prefix){
    std::istringstream s(prefix);std::string gate;
    int rem[13];std::fill(rem,rem+13,4);
    int count=0;
    while(std::getline(s,gate,',')){
        int a,b;check(std::sscanf(gate.c_str(),"%d:%d",&a,&b)==2,"syntax");
        check(a>=0&&a<13&&b>=0&&b<13&&a!=b,"pair");
        int need=std::min(rem[a],rem[b]);rem[a]=rem[b]=99;
        if(need<99)rem[pol?b:a]=need-1;
        ++count;
    }
    check(m+count==30,"length");
    unsigned start=0;
    for(int j=0;j<13;++j)if(rem[j]<99)track(start,root,j,rem[j]);
    return start;
}
}
int main(int argc,char**argv){
    using namespace pathcut;
    try{
        check(argc==5,"pathcut graph prefix polarity new.graph");
        load(argv[1]);check(n==13&&k==6,"dimension");
        pol=std::atoi(argv[3]);check(pol==0||pol==1,"polarity");
        span.resize(graph.size());range(root);
        unsigned start=initial(argv[2]);
        std::cout<<"start "<<start<<" spans";
        for(int i=0;i<13;++i)std::cout<<" "<<int(span[root].lo[i])<<"-"<<int(span[root].hi[i]);
        std::cout<<std::endl;
        if(FILE*f=std::fopen(argv[4],"rb")){std::fclose(f);throw std::runtime_error("exists");}
        out=std::fopen(argv[4],"wb");check(out,"output");
        std::fprintf(out,"13 6 %d %10d\n",m,-1);
        int found=go(root,start);
        std::cout<<"polarity "<<pol<<" states "<<visits.size()<<" root "<<found<<" edges "<<edges<<std::endl;
        if(found>0){std::rewind(out);std::fprintf(out,"13 6 %d %10d\n",m,found);}
        check(!std::ferror(out)&&!std::fclose(out),"close");return 0;
    }catch(const std::exception& e){std::fprintf(stderr,"pathcut: %s\n",e.what());return 2;}
}
