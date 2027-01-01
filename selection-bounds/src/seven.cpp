/* Bound the 7-failure case. All dependencies use read-only L3 audit headers. */
#include "audit.hpp"
#include <cassert>
#include <sstream>
struct Sample {
    unsigned ones;
    int good,bad;
    uint16_t green[1716],red[7];
} flow[33];
int trace[31],caseID,secs;
long long rejected,post,attempts,reached;
bool inGreen[8192];
bool send(const Sample &p,Sample &q,int a,int b,int d,bool mark){
    // mark means force the bit at a to zero, and b<0 means that this is the insertion step.
    int A=1<<a,B=b<0?0:1<<b;
    auto op=[=](int x){return (x&(A|B))==A?x^(A|B):x;};
    q.ones=ALL;q.good=q.bad=0;
    Frame& z=path[d];
    if(mark)for(int i=0;i<z.n;i++)inGreen[z.row[i]]=true;
    for(int i=0;i<p.good;i++){
        int v=op(p.green[i]);
        if(!inGreen[v]){
            q.green[q.good++]=v;
            inGreen[v]=true;
            q.ones&=v;
        }
    }
    bool ok=true;
    if(mark&&q.good+z.n>(1<<(30-d)))ok=false;
    for(int i=0;i<p.bad;i++){
        int r=p.red[i];
        if(b<0&&!(r&A))continue;
        int v=op(r);
        if(inGreen[v])ok=false;
        q.red[q.bad++]=v;
    }
    for(int i=0;i<q.good;i++)inGreen[q.green[i]]=false;
    if(mark)for(int i=0;i<z.n;i++)inGreen[z.row[i]]=false;
    return ok;
}
void dfs(int d,U fresh,Bans ban,bool mark){
    if(++nodes>limit||(!(nodes%2048)&&elapsed()>secs))throw runtime_error("LIMIT");
    if(nodes%50000==0)cout<<"progress "<<caseID<<" "<<nodes<<" "<<d<<" "<<elapsed()<<" post "<<post<<endl;
    ++atDepth[d];post+=mark;
    Frame& p=path[d];Sample &s=flow[d+mark],&t=flow[d+mark+1];
    if(!mark){
        for(U y=s.ones;y;){
            int i=take(y);++attempts;
            if(send(s,t,i,-1,d,true)){
                trace[d]=16*i+15;
                Bans child=ban;
                child[i]=0;for(U &v:child)v&=~(1<<i);
                dfs(d,fresh,child,true);
            }
            trace[d]=-1;
        }
    }
    if(d==30){
        if(mark)throw runtime_error("WITNESS");
        return;
    }
    for(U x=p.active;x;){
        int i=take(x);
        for(U y=x&~ban[i];y;){
            int j=take(y);U touched=(1<<i)|(1<<j);
            if((fresh&touched)==touched)continue;
            trace[d+mark]=16*i+j;
            Frame& q=path[d+1];
            Reason reason=INACTIVE;
            try{reason=advance(p,q,i,j,d+1);}
            catch(const runtime_error &e){
                if(q.n!=1||d!=29||string(e.what())!="singleton reached")throw;
                reason=OPEN;++reached;
            }
            if(reason==OPEN){
                if(!send(s,t,i,j,d+1,mark))++rejected;
                else if(q.n==1||(!q.reject(d+1) && (d<11||d>23||Minor::check(q.row,q.n,29-d,true)))){
                    Bans child=ban;child[i]=child[j]=0;for(U&v:child)v&=~touched;
                    dfs(d+1,fresh&~touched,child,mark);
                }
            }
            ban[i]|=1<<j;
            trace[d+mark]=-1;
        }
    }
}
void run(int m,int r[7]){
    fill(trace,trace+31,-1);
    int fresh=ALL;
    Frame& p=path[0];p.n=0;
    Sample& s=flow[0];s.ones=ALL;s.good=0;s.bad=7;
    for(int j=0;j<7;j++)s.red[j]=r[j];
    for(int x=0;x<8192;x++)if(weight(x)==6){
        numberOf[x]=p.n;p.row[p.n]=x;p.pins[p.n++]=(ALL^x)|(x<<13);
    }else if(weight(x)==7&&find(r,r+7,x)==r+7){
        s.green[s.good++]=x;s.ones&=x;
    }
    need(s.good==1709,"bad rows");
    p.census();p.loss[0]=PINS;
    for(int i=0;i<13;i++)for(int e=0;e<=1;e++)p.possible[e][i]=PINS^(1u<<(i+13*(1-e)));
    for(int j=1;j<=m;j++){
        int a=2*j-2,b=a+1;
        need(advance(path[j-1],path[j],a,b,j)==OPEN,"root");
        need(!flow[j-1].ones,"early marker");
        need(send(flow[j-1],flow[j],a,b,j,false),"initial failure");
        trace[j-1]=16*a+b;fresh^=3<<a;
    }
    dfs(m,fresh,{},false);
}
int main(int argc,char**argv){
    try{
        need(argc==6,"types start end states seconds");
        int first=stoi(argv[2]),last=stoi(argv[3]);limit=stol(argv[4]);secs=stoi(argv[5]);
        need(first>0 && last>=first && limit>0 && secs>0,"range");
        ifstream file(argv[1]);started=clock();
        for(int e=0;e<2;e++)importL1("data/l1",e);
        for(caseID=1;caseID<=last;caseID++){
            int m=0,r[7]={};file>>m;for(int &x:r)file>>x;
            need(file.good()&&(m==3||m==4),"bad input");
            if(caseID<first)continue;
            auto prev=nodes;run(m,r);
            cout<<"DONE "<<caseID<<" nodes "<<nodes-prev<<" cumulative "<<nodes<<" seconds "<<elapsed()
                <<" collisions "<<rejected<<" marker attempts "<<attempts<<" post "<<post<<" terminal "<<reached<<endl;
        }
        cout<<"EXHAUSTED "<<first<<".."<<last<<endl;
    }catch(exception&e){
        cerr<<"STOP "<<e.what()<<" case "<<caseID<<" nodes "<<nodes<<endl;
        for(int x:trace)if(x>=0)cerr<<hex<<x<<" ";
        cerr<<endl;return 1;
    }
}
