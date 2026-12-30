// Independent negative-case checker for a prescribed complete first and
// second layer. No ordered bans, no cross transfer, no production graph.
#include "../cross/audit_cross.hpp"
#include "../short/twopins.hpp"
struct Key{
    Image im={};
    U tags=0,slot;
    Key(const Frame&p,U cold){
        int ix[N],order[N];
        for(int j=0;j<N;++j)order[j]=j;
        sort(order,order+N,[&](int i,int j){
            if(((cold>>i)^(cold>>j))&1)return bool((cold>>i)&1);
            if(p.count[i]!=p.count[j])return p.count[i]<p.count[j];
            return i<j;
        });
        for(int j=0;j<N;++j){
            ix[order[j]]=1<<j;
            tags|=((cold>>order[j])&1)<<j;
        }
        for(int i=0;i<p.n;++i){
            int z=0;
            for(U w=p.row[i];w;)z+=ix[take(w)];
            int a=numberOf[z];im[a/32]|=1u<<(a%32);
        }
        U h=tags;
        for(U w:im)h=scatter(w^h);
        slot=h%(1<<20);
    }
};
struct ClosedKey{Image im;U tags;int d;};
vector<ClosedKey> dead;
long long reused;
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
void expand(int d,U cold,Bans ban){
    Frame &p=path[d];
    if(++nodes>limit||(!(nodes%1024)&&elapsed()>3400))throw runtime_error("budget exceeded");
    if(!(nodes%250000))cout<<"progress "<<nodes<<" time "<<elapsed()<<endl;
    p.strengthen(d);
    for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
        U touch=(1u<<i)|(1u<<j);
        if((touch&cold)==touch)continue;
        if(ban[i]>>j&1)continue;
        edge[d+1]=16*i+j;
        Frame &z=path[d+1];
        if(advance(p,z,i,j,d+1)==OPEN&&!z.reject(d+1)&&!duo.reject(d+1,i,j)){
            U flags=cold&~touch;
            Key k(z,flags);
            if(memo(k,d+1))++reused;
            else if(d+1<12||d+1>24||weight(z.active)<6||Minor::check(z.row,z.n,29-d,true)){
                Bans next=ban;
                next[i]=next[j]=0;for(auto &v:next)v&=~touch;
                expand(d+1,flags,next);
                insertKey(k,d+1);
            }
        }
        ban[i]|=1u<<j;
    }
}
void task(int m,string s){
    need(m>=1&&m<=6&&s.size()>=2&&s.size()<=12&&!(s.size()%2),"argument");
    int d=0;U cold=ALL;
    auto apply=[&](int a,int b){
        edge[d+1]=16*a+b;
        if(advance(path[d],path[d+1],a,b,d+1)!=OPEN)return false;
        ++d;
        return !duo.reject(d,a,b)&&!path[d].reject(d);
    };
    for(int j=0;j<m;++j)if(!apply(2*j,2*j+1))return;
    for(size_t j=0;j<s.size();j+=2){
        int g=stoi(s.substr(j,2),nullptr,16),a=g/16,b=g%16;
        need(a<b&&b<N&&a<2*m&&a/2!=b/2&&(cold>>a&1)&&(cold>>b&1),"matching");
        cold^=1u<<a|1u<<b;
        if(!apply(a,b))return;
    }
    expand(d,cold,{});
}
int main(int argc,char **argv){
    started=clock();
    try{
        need(argc==2,"replay maxnodes < cases.txt");limit=stol(argv[1]);
        need(limit>=1&&limit<=16000000,"node cap");
        for(int e=0;e<2;++e)importL1("../../l1",e);
        dead.reserve(1<<20);
        Frame &p=path[0];
        for(int w=0;w<8192;++w)if(weight(w)==6){
            numberOf[w]=p.n;p.row[p.n]=w;p.pins[p.n++]=(ALL^w)|(w<<13);
        }
        p.census();p.loss[0]=PINS;duo.init();
        for(int i=0;i<N;++i)for(int e=0;e<=1;++e)p.possible[e][i]=PINS^(1u<<(i+13*(1-e)));
        int m,num=0;string s;
        while(cin>>m>>s){
            cout<<"begin "<<m<<" "<<s<<endl;
            auto base=nodes;
            task(m,s);++num;
            cout<<"EMPTY "<<m<<" "<<s<<" expanded "<<nodes-base<<" total "<<nodes<<" time "<<elapsed()<<endl;
        }
        need(num>0&&cin.eof(),"input");
        cout<<"VERIFIED "<<num<<" expanded "<<nodes<<" reused "<<reused<<" keys "<<dead.size()<<" seconds "<<elapsed()<<endl;
    }catch(exception &e){
        cerr<<"STOP "<<e.what()<<endl;
        for(int i=1;i<=30&&edge[i];++i)cerr<<hex<<edge[i]<<" ";
        cerr<<endl;
        return 1;
    }
}
