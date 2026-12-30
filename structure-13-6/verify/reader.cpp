#include "audit.hpp"
void verify(Tape &t,int depth,Bans banned){
    if(++nodes>limit)throw runtime_error("pilot limit");
    if(!(nodes%1024)&&elapsed()>420)throw runtime_error("time limit");
    if(!(nodes%100000))cout<<"progress "<<nodes<<" seconds "<<elapsed()<<endl;
    ++atDepth[depth];
    Frame &p=path[depth];
    p.strengthen(depth);
    int d=depth+1;
    for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){
        int g=a*16+b;
        bool tagged=t.peek()==g;
        edge[d]=g;
        Reason result=(banned[a]>>b&1)?BANNED:advance(p,path[d],a,b,d,tagged);
        if(tagged){
            if(result!=OPEN)throw runtime_error("unexpected expansion "+string(names[result]));
            t.expect(g);
            Bans next=banned;
            next[a]=next[b]=0;
            for(auto &v:next)v&=~((1<<a)|(1<<b));
            verify(t,d,next);
            Lookup(path[d]).close(d);
            result=EXPLICIT;
        }else if(result==OPEN){
            const Frame &z=path[d];
            if(z.reject(d))result=PROJECTION;
            else if(Lookup(z).previous(d))result=REUSED;
            else if(weight(z.active)>=6 && d>=12 && d<=24 &&
                 !Minor::check(z.row,z.n,30-d,true))result=MINOR;
            else{
                cerr<<"uncovered gate near byte "<<t.pos<<", depth "<<d<<" prefix ";
                for(int i=1;i<=d;++i)fprintf(stderr,"%02x",edge[i]);
                cerr<<" m="<<z.n<<" q="<<weight(z.active)<<endl;
                throw runtime_error("missing proof");
            }
        }
        ++stat[result];
        banned[a]|=1u<<b;
    }
    t.expect(0);
}
int main(int argc,char **argv){
    started=clock();
    try{
        need(argc==4,"usage: reader L1-cert-directory block13_6.tree node-limit");
        limit=stol(argv[3]);need(0<limit&&limit<=730000,"node limit 1..730000");
        importL1(argv[1],0);importL1(argv[1],1);
        db.reserve(limit);
        Tape t(argv[2],13,6,30);
        Frame &f=path[0];
        for(int w=0;w<=ALL;++w)if(weight(w)==6){
            numberOf[w]=f.n;f.row[f.n]=w;
            f.pins[f.n++]=(w<<13)|(ALL^w);
        }
        f.loss[0]=PINS;
        for(int e=0;e<2;++e)for(int i=0;i<13;++i)f.possible[e][i]=PINS^(1u<<(13*(1-e)+i));
        f.census();
        int d=0;
        for(int g:{0x01,0x02,0x12,0x13}){
            t.expect(g);edge[d+1]=g;
            need(advance(path[d],path[d+1],g/16,g%16,d+1)==OPEN,"prefix");
            ++d;
        }
        verify(t,4,{});
        for(int j=0;j<4;++j)t.expect(0);
        t.end();
        stats();
        long long sum=0;for(auto v:stat)sum+=v;
        need(sum==78*nodes&&stat[EXPLICIT]+1==nodes,"branch accounting");
        cout<<"VERIFIED no 26-gate suffix; total nodes including pre-root "<<nodes+4<<endl;
    }catch(const exception& e){
        stats();cerr<<"STOP "<<e.what()<<endl;return 1;
    }
}


