// Track the first contact after one three-wire sorter. Reuse only the graph parser.
#define main original_counter_main
#if __has_include("../classes/counter.cpp")
#include "../classes/counter.cpp"
#else
#include "counter.cpp"
#endif
#undef main
FILE *sink;
std::unordered_map<U,int> memo_;
long long links=0;
int id_=1;
int visit(int u,int l,int h){
    if(!graph[u].head)return (l==15&&h==15)?0:-1;
    U key=(U(u)<<8)|U(l*16+h);
    auto old=memo_.find(key);
    if(old!=memo_.end())return old->second;
    int id=-1;
    for(unsigned i=graph[u].head;i;i=arcs[i].next){
        const Edge &z=arcs[i];
        int a=z.a(),b=z.b(),f=l,r=h;
        if(l<15){
            if(l==a||l==b){
                if(!(graph[z.v].active>>z.move(a)&1))continue;
                f=15;
            }else f=z.move(l);
        }
        if(h<15){
            if(h==a||h==b){
                if(!(graph[z.v].active>>z.move(b)&1))continue;
                r=15;
            }else r=z.move(h);
        }
        int v=visit(z.v,f,r);
        if(v<0)continue;
        if(id<0)id=id_++;
        std::fprintf(sink,"%d %d %d %d",id,v,a,b);
        for(int j=0;j<n;j++)std::fprintf(sink," %d",z.move(j));
        std::fputc('\n',sink);
        links++;
    }
    memo_[key]=id;
    return id;
}
int main(int argc,char **argv){
    if(argc!=4)return 1;
    load(argv[1]);check(m==27&&n==13&&k==6,"parameters");
    int mode=std::atoi(argv[2]);check(mode>0&&mode<4,"mode");
    sink=std::fopen(argv[3],"wb");check(sink,"output");
    std::fprintf(sink,"13 6 27 %10d\n",0);
    int top=visit(root,(mode&1)?0:15,(mode&2)?2:15);
    std::printf("filtered %d %lld top %d\n",id_,links,top);
    if(top>0){
        std::rewind(sink);std::fprintf(sink,"13 6 27 %10d\n",top);
    }
    check(!std::ferror(sink)&&!std::fclose(sink),"output");
    return top>0?0:3;
}
