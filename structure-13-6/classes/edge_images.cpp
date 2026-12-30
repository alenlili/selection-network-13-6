// Replay all stored edges on literal images of all 1,716 inputs, without
// using the projected X,Y,Z representation or an acceptance cache.
#define COUNTER_LIBRARY
#include "counter.cpp"
#include <sstream>
using Rows=vector<uint16_t>;
int last[8192]{},stamp=0;
Rows image0(const char* s){
    std::istringstream in(s);std::string atom;
    vector<std::pair<int,int>> prefix;
    while(std::getline(in,atom,',')){
        int a,b;check(std::sscanf(atom.c_str(),"%d:%d",&a,&b)==2,"syntax");
        check(std::min(a,b)>=0&&std::max(a,b)<13&&a!=b,"gate");
        prefix.emplace_back(1<<a,1<<b);
    }
    check(int(prefix.size())+m==30,"length");
    Rows rows;++stamp;
    for(int x=0;x<8192;++x)if(__builtin_popcount(x)==6){
        int y=x;
        for(auto p:prefix)
            if((y&p.first)&&!(y&p.second))y^=p.first|p.second;
        if(last[y]!=stamp){last[y]=stamp;rows.push_back(uint16_t(y));}
    }
    return rows;
}
int main(int argc,char**argv){
    try{
        check(argc==3,"edge_images graph prefix");
        load(argv[1]);check(n==13&&k==6,"dimension");
        vector<Rows> im(graph.size());im[root]=image0(argv[2]);
        std::cout<<"root image "<<im[root].size()<<std::endl;
        U tested=0;int checked=0;
        for(int h=0;h<=m;++h)for(unsigned u=0;u<graph.size();++u){
            if(graph[u].depth!=h)continue;
            Rows& xs=im[u];check(!xs.empty(),"missing image");
            int meet=8191,join=0;
            for(int x:xs){meet&=x;join|=x;}
            check((join^meet)==graph[u].active,"wrong active support");
            check((xs.size()==1)==(h==m),"terminal count");
            for(unsigned q=graph[u].head;q;q=arcs[q].next){
                const Edge&e=arcs[q];Rows& ys=im[e.v];bool create=ys.empty();
                int a=1<<e.a(),b=1<<e.b(),mask=a|b;
                int lo[64]={},hi[128]={};
                for(int x=1;x<64;++x)lo[x]=lo[x&(x-1)]|(1<<e.move(__builtin_ctz(x)));
                for(int x=1;x<128;++x)hi[x]=hi[x&(x-1)]|(1<<e.move(6+__builtin_ctz(x)));
                bool less=false,more=false;unsigned distinct=0;++stamp;
                for(int x:xs){
                    if((x&mask)==a){more=true;x^=mask;}
                    else if((x&mask)==b)less=true;
                    int y=lo[x&63]|hi[x>>6];
                    if(last[y]==stamp)continue;
                    last[y]=stamp;++distinct;
                    if(create)ys.push_back(uint16_t(y));
                }
                check(less&&more,"inactive comparator");
                check(distinct==ys.size(),"edge image size");
                if(!create)for(int y:ys)check(last[y]==stamp,"edge image mismatch");
                tested+=xs.size();++checked;
            }
            Rows().swap(xs);
        }
        check(unsigned(checked)==arcs.size()-1,"edge coverage");
        std::cout<<"OK edges "<<checked<<" rows tested "<<tested<<std::endl;
        return 0;
    }catch(const std::exception&e){std::fprintf(stderr,"edge_images: %s\n",e.what());return 2;}
}
