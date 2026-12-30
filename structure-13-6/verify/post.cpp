// Full coverage verifier for postorder graphs. No dependence on a producer run/tree.
#include "audit.hpp"
#include <sstream>
struct Arc{ int pair,id; array<unsigned char,13> to; };
struct Vertex{ vector<Arc> out; Image img={}; int depth=-1; };
vector<Vertex> graph;
long long live=0,accepted=0,omitted=0;
int shortcut;
long long diamonds=0,finished=0;
bool complete[220001];
void tick(int d){
    ++atDepth[d];
    if(nodes && !(nodes%100000))cout<<"dead nodes "<<nodes<<" live seen "<<live<<" elapsed "<<elapsed()<<endl;
    if(++nodes>limit)throw runtime_error("expansion limit");
    if(!(nodes%1024)&&elapsed()>7200)throw runtime_error("time limit");
}
// Replace a bucket on collision. A hash alone never proves reuse.
struct Bounded: Lookup{
    explicit Bounded(const Frame &z):Lookup(z){}
    bool previous(int d)const{
        int idx=head[bucket];
        return idx && db[idx-1].depth<=d && db[idx-1].key==key;
    }
    void close(int d)const{
        int &idx=head[bucket];
        if(idx){if(db[idx-1].depth>=d)db[idx-1]={key,0,d};}
        else{db.push_back({key,0,d});idx=db.size();}
    }
};
void omit(int d,int i,int j,const Bans &ban){
    if(ban[i]>>j&1){++stat[BANNED];return;}
    Frame &z=path[d+1];
    Reason why=advance(path[d],z,i,j,d+1);
    if(why==OPEN){
        if(z.reject(d+1))why=PROJECTION;
        else{
            Bounded memo(z);
            if(memo.previous(d+1))why=REUSED;
            else if(shortcut>0 && d+1>=12 && d+1<=24 && weight(z.active)>=6 &&
                !Minor::check(z.row,z.n,29-d,true))why=MINOR;
            else{
                tick(d+1);
                if(shortcut==2)z.strengthen(d+1);
                Bans next=ban;
                next[i]=next[j]=0;
                for(auto &v:next)v&=~((1u<<i)|(1u<<j));
                for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){
                    omit(d+1,a,b,next);
                    next[a]|=1u<<b;
                }
                memo.close(d+1);
                why=EXPLICIT;
            }
        }
    }
    ++stat[why];
}
void transport(Frame &z,const Arc &e){
    U c[2][13];
    for(int t=0;t<2;++t){
        U f=0;
        for(int i=0;i<13;++i){
            c[t][e.to[i]]=z.possible[t][i];
            if(z.force[t]>>i&1)f|=1u<<e.to[i];
        }
        z.force[t]=f;
    }
    memcpy(z.possible,c,sizeof c);
    for(int i=0;i<z.n;++i){
        int w=0;
        for(U x=z.row[i];x;)w|=1<<e.to[take(x)];
        z.row[i]=w;
    }
    z.census();
}
void visit(int id,int d){
    Frame &p=path[d];
    Vertex &v=graph[id];
    Image y={};
    for(int j=0;j<p.n;++j){
        int k=numberOf[p.row[j]];y[k/32]|=1u<<(k%32);
    }
    if(v.depth!=-1){
        need(d==v.depth&&y==v.img,"inconsistent destination");
        return;
    }
    v.img=y;v.depth=d;
    ++live;
    need((id==0)==(p.n==1)&&(d==30)==(id==0),"bad terminal");
    if(!id){complete[id]=true;++finished;return;}
    need(!v.out.empty(),"dead vertex in graph");
    if(shortcut>=2)p.strengthen(d);
    Bans ruled={};
    const Arc *found[256]={};
    for(const auto &e:v.out){
        need(!found[e.pair],"duplicate pair");
        found[e.pair]=&e;
    }
    for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
        Frame &z=path[d+1];
        int g=16*i+j;
        const Arc *e=found[g]; if(d==3)cout<<"root pair "<<i<<" "<<j<<" listed "<<(e!=nullptr)<<" dead "<<nodes<<" live "<<live<<" time "<<elapsed()<<endl;
        if(e){
            if(d<29){
                need(advance(p,z,i,j,d+1)==OPEN&&!z.reject(d+1),"inadmissible edge");
                transport(z,*e);
            }else{
                int word=-1;
                for(int r=0;r<p.n;++r){
                    int w=p.row[r];
                    if((w>>i&1)&&!(w>>j&1))w^=(1<<i)|(1<<j);
                    need(word==-1||word==w,"terminal not reached");
                    word=w;
                }
                z.n=1;z.row[0]=0;
                for(U x=word;x;)z.row[0]|=1u<<e->to[take(x)];
            }
            ++accepted;visit(e->id,d+1);
            need(complete[e->id],"child not yet proved");
            ruled[i]|=1u<<j;
        }
    }
    // A listed disjoint edge can commute to the front of a hypothetical
    // missing completion. Its child is already complete; check the second
    // edge in that child would imply a listed first edge here.
    for(const auto& e:v.out){
        int inverse[N];
        for(int k=0;k<N;k++)inverse[e.to[k]]=k;
        for(const auto& t:graph[e.id].out){
            int a=inverse[t.pair/16],b=inverse[t.pair%16];
            if(a>b)swap(a,b);
            if(a==e.pair/16||a==e.pair%16||b==e.pair/16||b==e.pair%16)continue;
            need(found[a*16+b],"missing commuting edge");
            ++diamonds;
        }
    }
    for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
        if(!found[16*i+j]){
            ++omitted;
            omit(d,i,j,ruled);
            ruled[i]|=1u<<j;
        }
    }
    complete[id]=true;
    if(++finished%10000==0)cout<<"closed vertices "<<finished<<" dead "<<nodes<<" elapsed "<<elapsed()<<endl;
}
int main(int argc,char **argv){
    try{
        started=clock();
        need(argc>=5,"usage: graph L1-cert-directory graph-file limit -2|-1|0|1|2 prefix-hex ...");
        limit=stol(argv[3]);shortcut=stoi(argv[4]);
        need(limit>0&&limit<=18000000&&shortcut>=-2&&shortcut<=2,"range");
        if(shortcut!=-2)importL1(argv[1],0);
        if(shortcut!=-1)importL1(argv[1],1);
        db.reserve(min<long>(limit,1<<20));
        ifstream f(argv[2]);string line;
        need(bool(getline(f,line)),"missing header");
        int n,k,m,root;
        istringstream header(line);
        string extra;
        need((header>>n>>k>>m>>root)&&!(header>>extra)&&n==13&&k==6&&m==30-(argc-5)
            &&m>0&&root>0&&root<=220000,"header");
        graph.resize(root+1);
        int narcs=0;
        while(getline(f,line)){
            istringstream row(line);
            int u,v,a,b;
            need((row>>u>>v>>a>>b)&&u<=root&&v>=0&&v<u&&0<=a&&a<b&&b<13,"arc");
            Arc e={16*a+b,v,{}};U set=0;
            for(auto &c:e.to){
                int value;
                need((row>>value)&&value>=0&&value<N,"range");c=value;set|=1u<<c;
            }
            need(set==ALL&&!(row>>extra),"permutation");
            graph[u].out.push_back(e);
            need(++narcs<=1030000,"graph memory limit");
        }
        need(f.eof()&&!f.bad(),"read");
        Frame &p=path[0];
        for(int w=0;w<=ALL;++w)if(weight(w)==6){
            numberOf[w]=p.n;p.row[p.n]=w;
            p.pins[p.n++]=(w<<13)|(ALL^w);
        }
        // A negative mode tracks just one input literal: x0=0 (-1), x0=1 (-2).
        p.loss[0]=shortcut==-1?1u:shortcut==-2?(1u<<13):PINS;
        for(int e=0;e<2;++e)for(int i=0;i<13;++i)p.possible[e][i]=PINS^(1u<<(13*(1-e)+i));
        p.census();
        for(int d=0;d<30-m;++d){
            int g=stoi(argv[5+d],nullptr,16);
            need(g>=0&&g/16<N&&g%16<N&&g/16!=g%16,"prefix");
            need(advance(path[d],path[d+1],g/16,g%16,d+1)==OPEN,"prefix gate");
        }
        cout<<"root rows "<<path[30-m].n<<" vertices "<<graph.size()<<" arcs "<<narcs<<" mode "<<shortcut<<endl;
        visit(root,30-m);
        cout<<"finished "<<finished<<" checked disjoint steps "<<diamonds<<endl;need(finished==live,"proof count");need(live==(long long)graph.size()&&accepted==narcs,"unreachable");
        need(accepted+omitted==78*(live-1),"graph accounting");
        stats();
        long long checks=0;for(auto s:stat)checks+=s;
        need(checks==omitted+78*nodes&&stat[EXPLICIT]==nodes,"omission accounting");
        cout<<"VERIFIED vertices "<<live<<" accepted "<<accepted<<" absent "<<omitted<<" deeper "<<78*nodes<<endl;
    }catch(const exception &e){
        stats();cerr<<"STOP "<<e.what()<<endl;return 1;
    }
}



