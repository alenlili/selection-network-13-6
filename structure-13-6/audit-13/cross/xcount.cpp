// Count all normalized linear suffixes directly. No live graph, no producer caches.
#include "audit_cross.hpp"
#include "../short/twopins.hpp"
using Count=uint64_t;
struct Cell{Image key;Count ways;int d;};
vector<Cell> cells;
long long startedNodes,hits;
bool dualTest;
Count paths(int depth,Bans banned={}){
    Frame &p=path[depth];
    Lookup k(p);
    int pos=head[k.bucket];
    if(pos){
        const auto &q=cells[pos-1];
        if(q.d<=depth&&q.key==k.key){++hits;return q.d==depth?q.ways:0;}
    }
    if(++nodes>limit||(!(nodes%1024)&&elapsed()>600))throw runtime_error("limit");
    ++atDepth[depth];
    if(!(nodes%50000))cout<<"progress "<<nodes<<" seconds "<<elapsed()<<endl;
    if(depth>=12&&depth<=24&&weight(p.active)>=6&&!Minor::check(p.row,p.n,30-depth,true))return 0;
    p.strengthen(depth);
    Count ans=0;
    for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){
        if(depth==29){
            // Last move: directly test the image, without pruning.
            int out=-1;
            for(int i=0;i<p.n;++i){
                int w=p.row[i];
                if((w>>a&1)&&!(w>>b&1))w^=(1<<a)|(1<<b);
                if(out!=-1&&out!=w){out=-1;break;}out=w;
            }
            ans+=out>=0;continue;
        }
        if(banned[a]>>b&1)continue;
        Frame &z=path[depth+1];
        Count add=0;
        if(advance(p,z,a,b,depth+1)==OPEN&&!z.reject(depth+1)&&
           (!dualTest||!duo.reject(depth+1,a,b))){
            Bans next=banned;
            next[a]=next[b]=0;
            for(U &v:next)v&=~((1u<<a)|(1u<<b));
            add=paths(depth+1,next);
        }
        if(!add)banned[a]|=1u<<b;
        if(add>UINT64_MAX-ans)throw runtime_error("overflow");
        ans+=add;
    }
    int &slot=head[k.bucket];
    if(!slot){slot=cells.size()+1;cells.push_back({k.key,ans,depth});}
    else cells[slot-1]={k.key,ans,depth};
    return ans;
}
int main(int argc,char **argv){
    try{
        need(argc==2,"xcount 0|1");dualTest=stoi(argv[1])==1;
        limit=800000;started=clock();
        importL1("../../l1",0);
        importL1("../../l1",1);
        Frame &p=path[0];
        for(int w=0;w<=ALL;++w)if(weight(w)==6){
            numberOf[w]=p.n;p.row[p.n]=w;p.pins[p.n++]=(ALL^w)|(w<<13);
        }
        p.census();p.loss[0]=PINS;if(dualTest)duo.init();
        for(int i=0;i<13;++i)for(int e=0;e<=1;++e)p.possible[e][i]=PINS^(1u<<(i+13*(1-e)));
        const char *prefix[]={"01230312","012345032514","01234567032547","0123456789ab03478b",
                              "0123456789ab0325698b","0123456789032569"};
        cells.reserve(limit);
        for(int instance=0;instance<6;++instance){
            string s=prefix[instance];int d=0;
            memset(head,0,sizeof head);cells.clear();hits=nodes=0;
            for(int i=0;i<int(s.size());i+=2){
                int pair=stoi(s.substr(i,2),nullptr,16),a=pair/16,b=pair%16;
                need(advance(path[d],path[d+1],a,b,d+1)==OPEN,"prefix gate");
                ++d;
                if(dualTest)need(!duo.reject(d,a,b),"prefix 11-line filter");
            }
            auto r=paths(d);
            cout<<"prefix "<<s<<" rows "<<path[d].n<<" nodes "<<nodes<<" memo "<<hits
                <<" paths "<<r<<" elapsed "<<elapsed()<<endl;
            need(instance==5?r>0:r==0,"unexpected viability");
        }
        cout<<"VERIFIED counting complete; dual "<<dualTest<<endl;
    }catch(exception&e){cerr<<"STOP "<<e.what()<<endl;return 1;}
}
