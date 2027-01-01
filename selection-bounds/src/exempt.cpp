// Verify absence of a short-side solution. Only independent audit-13 modules used.
#include "audit.hpp"
#include "twopins.hpp"
struct Flags {U raw,once;};
int side,mode;
long long pairs,untouched,over,commuted;
struct Key{
    Image im={};U tags=0,slot;
    Key(const Frame&p,Flags f){
        // Color 1 = virgin. Color 2 = endpoint of a one-gate path.
        // Colors are part of the permuted image, not just the lookup hash.
        int ix[N],order[N],col[N];
        for(int j=0;j<N;++j){
            order[j]=j;
            col[j]=((f.raw>>j)&1)*(j==12?3:1)+2*((f.once>>j)&1);
        }
        sort(order,order+N,[&](int i,int j){
            if(col[i]!=col[j])return col[i]<col[j];
            if(p.count[i]!=p.count[j])return p.count[i]<p.count[j];
            return i<j;
        });
        for(int j=0;j<N;++j){
            ix[order[j]]=1<<j;
            tags|=U(col[order[j]])<<(2*j);
        }
        for(int i=0;i<p.n;++i){
            int z=0;
            for(U w=p.row[i];w;)z+=ix[take(w)];
            int a=numberOf[z];im[a/32]|=1u<<(a%32);
        }
        U h=tags;
        for(U w:im)h=scatter(w^h);
        slot=h%(1<<19);
    }
};
struct ClosedKey{Image im;U tags;int d;};
vector<ClosedKey> dead;
bool memo(const Key&k,int d){
    int loc=head[k.slot];
    if(!loc)return false;
    auto &v=dead[loc-1];
    return v.d<=d&&v.tags==k.tags&&v.im==k.im;
}
void insertKey(const Key&k,int d){
    int &loc=head[k.slot];
    if(!loc){dead.push_back({k.im,k.tags,d});loc=dead.size();}
    else dead[loc-1]={k.im,k.tags,d};
}
void expand(int d,Flags f,Bans ban){
    Frame &p=path[d];
    if(++nodes>limit||(!(nodes%1024)&&elapsed()>55))throw runtime_error("limit");
    if(!(nodes%100000))cout<<"expanded "<<nodes<<" time "<<elapsed()<<endl;
    ++atDepth[d];
    if(mode&1)p.strengthen(d);
    for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
        ++pairs;
        U touch=(1u<<i)|(1u<<j);
        if((touch&f.raw)==touch){++untouched;continue;}
        if(ban[i]>>j&1){++commuted;continue;}
        edge[d+1]=16*i+j;
        Frame &z=path[d+1];
        if(f.once&touch){
            bool possible=true;
            for(int q=0;q<p.n;++q)if((p.row[q]&touch)==(side?0:touch)){
                possible=false;break;
            }
            if(!possible){++over;ban[i]|=1u<<j;continue;}
        }
        Reason cut=advance(p,z,i,j,d+1);
        if(cut==OPEN){
            Flags t={f.raw&~touch,f.once&~touch};
            if(side>=0&&(f.raw&touch&~(1u<<12)))t.once|=1u<<(side?j:i);
            // Mixed columns are the only ones which can ever be used again.
            t.once&=z.active;
            if(z.reject(d+1))cut=PROJECTION;
            else if(duo.reject(d+1,i,j)){++duo.eliminated;cut=PROJECTION;}
            else{
                Key k(z,t);
                if(memo(k,d+1)){cut=REUSED;}
                else if((mode&2)&&d+1>=12&&d+1<=24&&weight(z.active)>=6&&
                        !Minor::check(z.row,z.n,29-d,true))cut=MINOR;
                else{
                    Bans next=ban;
                    next[i]=next[j]=0;for(auto &v:next)v&=~touch;
                    expand(d+1,t,next);
                    insertKey(k,d+1);
                    cut=EXPLICIT;
                }
            }
        }
        ++stat[cut];ban[i]|=1u<<j;
    }
}
int main(int argc,char **argv){
    started=clock();
    try{
        need(argc==6,"extremes side(-1 free,0 low,1 high) first-source-count last-source-count node-limit mode(1 force,2 minors)");
        side=stoi(argv[1]);int from=stoi(argv[2]),to=stoi(argv[3]);limit=stol(argv[4]);mode=stoi(argv[5]);
        need(side==0&&from>=1&&from<=to&&to<=6&&mode>=0&&mode<=3&&limit>0&&limit<=3000000,"arguments");
        for(int e=0;e<2;++e)importL1("data/l1",e);
        dead.reserve(min<long>(1<<19,limit));
        Frame &p=path[0];
        for(int w=0;w<8192;++w)if(weight(w)==6){
            numberOf[w]=p.n;p.row[p.n]=w;p.pins[p.n++]=(ALL^w)|(w<<13);
        }
        p.census();p.loss[0]=PINS;duo.init();
        for(int i=0;i<13;++i)for(int e=0;e<=1;++e)p.possible[e][i]=PINS^(1u<<(i+13*(1-e)));
        cout<<"side "<<side<<" mode "<<mode<<endl;
        Flags start={ALL,0};
        for(int m=1;m<=to;++m){
            int a=2*m-2,b=a+1;
            edge[m]=16*a+b;
            need(advance(path[m-1],path[m],a,b,m,true)==OPEN,"invalid first layer");
            need(!duo.reject(m,a,b),"dual source pin");start.raw^=3u<<a;
            if(side>=0)start.once|=1u<<(a+side);
            if(m<from)continue;
            dead.clear();memset(head,0,sizeof head);
            auto before=nodes;
            expand(m,start,{});
            cout<<"closed width "<<m<<" expanded "<<nodes-before<<" pairs "<<78*(nodes-before)<<" elapsed "<<elapsed()<<endl;
        }
        long long sum=0;
        for(int i=0;i<OPEN;++i){if(i!=BANNED)cout<<names[i]<<" "<<stat[i]<<" ";sum+=stat[i];}
        cout<<"raw-raw "<<untouched<<" commuting "<<commuted<<" cap "<<over<<endl;
        need(sum+untouched+commuted+over==pairs&&pairs==78*nodes&&stat[EXPLICIT]+to-from+1==nodes,"accounting");
        cout<<"double pins "<<duo.eliminated<<endl;
        cout<<"EXEMPT=12 VERIFIED EMPTY side "<<side<<" widths "<<from<<".."<<to<<" nodes "<<nodes<<" pairs "<<pairs<<endl;
    }catch(exception&e){
        cerr<<"STOP "<<e.what()<<" nodes "<<nodes<<endl;
        for(int i=1;i<=30&&edge[i];++i){cerr<<hex<<edge[i]<<" ";}cerr<<endl;
        return 1;
    }
}
