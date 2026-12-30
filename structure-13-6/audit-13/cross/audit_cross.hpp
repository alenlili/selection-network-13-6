// C++14. Independent verifier for a T14 tree of 13/6 with a required four-gate prefix.
#include "../profiles.hpp"
#include "../minor.hpp"
#include <ctime>
#include <cstring>
constexpr int N=13, ALL=8191;
constexpr U PINS=(1u<<26)-1;
struct Frame {
    int n, count[13];
    uint16_t row[1716];
    U pins[1716]; // all literal witnesses, i+13*e for x_i=e
    U loss[5]; // EXACT number of prefix gates which become uniform permutations
    U possible[2][13]; // bit p iff this column can equal e after pin p
    U active,force[2];
    void census(){
        memset(count,0,sizeof count);
        for(int j=0;j<n;++j)for(U v=row[j];v;)++count[take(v)];
        active=0;
        for(int i=0;i<N;++i)if(count[i]&&count[i]<n)active|=1u<<i;
    }
    bool profile(int depth,int pin,int erased)const{
        int e=pin/N, m=0, freq[N]={};
        for(int j=0;j<n;++j)if(pins[j]>>pin&1){
            ++m;
            for(U v=row[j];v;)++freq[take(v)];
        }
        int i=0;
        while(i<N && freq[i]!=e*m)++i;
        if(depth-erased>26)return false;
        if(i==N||!m||depth<erased)throw runtime_error("invalid pin");
        Profile f={};f[0]=m;
        for(int j=0;j<N;++j)if(i!=j)f[j+(j<i)]=freq[j];
        sort(f.begin()+1,f.end());
        return tables[e][depth-erased].count(f);
    }
    // Same polarity only. If more than 4 losses are forced, no completion.
    bool reject(int depth)const{
        U tight=loss[4];
        if(!(loss[2]|loss[3]|loss[4]))return false;
        for(int e=0;e<2;++e){
            U one=0,two=0;
            for(U live=active;live;){
                U fixed=PINS ^ possible[1-e][take(live)];
                if(fixed&(loss[4]|(one&loss[3])|(two&loss[2])))return true;
                two|=one&fixed;one|=fixed;
            }
            tight|=(one&loss[3])|(two&loss[2]);
        }
        while(tight){
            int j=take(tight);
            int cost=(loss[4]>>j&1)?4:(loss[3]>>j&1)?3:2;
            if(!profile(depth,j,cost))return true;
        }
        return false;
    }
    void strengthen(int d){
        for(int e=0;e<2;++e)for(U v=active&~force[e];v;){
            int i=take(v);
            U pins=~possible[1-e][i]&(loss[2]|loss[3]);
            bool forceNow=(pins&loss[3])!=0;
            while(pins&&!forceNow)forceNow=!profile(d,take(pins),2);
            if(forceNow)force[e]|=1u<<i;
        }
        if(!(force[0]|force[1]))return;
        // Validate every transported constraint by direct row-set membership.
        static bool in[8192];
        for(int l=0;l<n;++l)in[row[l]]=true;
        for(int e=0;e<2;++e)for(U marked=force[e];marked;){
            int a=take(marked);
            for(U v=active&~force[e];v;){
                int b=take(v);
                if(count[a]!=count[b])continue;
                int mask=(1<<a)|(1<<b);
                bool ok=true;
                for(int j=0;j<n;++j)if(((row[j]>>a)^(row[j]>>b))&1){
                    if(!in[row[j]^mask]){ok=false;break;}
                }
                if(ok)force[e]|=1u<<b;
            }
        }
        for(int l=0;l<n;++l)in[row[l]]=false;
    }
} path[31];
int positionOf[8192], numberOf[8192];
enum Reason { INACTIVE,BANNED,UNIFORM,FORCED,LOSS,SIZE,RANK,PROJECTION,REUSED,MINOR,EXPLICIT,OPEN };
const char* names[]={"inactive","commuting","uniform","forced","loss","size","rank","projection","reuse","minor","explicit"};
long long stat[OPEN],nodes;
int edge[31],atDepth[31];
Reason advance(const Frame &p,Frame &z,int a,int b,int d,bool skipForce=false){
    const int x=1<<a,y=1<<b;
    if(!(x&p.active)||!(y&p.active))return INACTIVE;
    U witness[4]={};z.n=0;
    for(int i=0;i<p.n;++i){
        int w=p.row[i],pattern=((w>>a)&1)+2*((w>>b)&1);
        witness[pattern]|=p.pins[i];
        if(pattern==1)w^=x|y;
        int &slot=positionOf[w];
        if(!slot){
            slot=++z.n;z.row[slot-1]=w;z.pins[slot-1]=p.pins[i];
        }else z.pins[slot-1]|=p.pins[i];
    }
    for(int i=0;i<z.n;++i)positionOf[z.row[i]]=0;
    if(!witness[1]||!witness[2])return UNIFORM;
    if(z.n==1)throw runtime_error("singleton reached");
    if(!skipForce && ((witness[3]&&(p.force[0]&(x|y)))||(witness[0]&&(p.force[1]&(x|y)))))return FORCED;
    if(z.n>(1<<(30-d)))return SIZE;
    U kept=witness[1]&witness[2];
    if(p.loss[4]&~kept)return LOSS;
    for(int h=0;h<=4;++h)z.loss[h]=(p.loss[h]&kept)|(h?(p.loss[h-1]&~kept):0);
    memcpy(z.possible,p.possible,sizeof p.possible);
    for(int e=0;e<=1;++e){
        z.force[e]=p.force[e]&~(x|y);
        z.possible[e][a]=z.possible[e][b]=witness[e*3];
        z.possible[e][e?b:a]|=witness[1]|witness[2];
    }
    z.census();
    if(d>18&&!Minor::enough(z.row,z.n,30-d))return RANK;
    return OPEN;
}
// Full 1716-bit images. Use the producer's tie order for reproducibility only.
using Image=array<U,54>;
U scatter(U z){
    z=(z^(z>>16))*0x7feb352du;
    z=(z^(z>>15))*0x846ca68bu;
    return z^(z>>16);
}
struct Closed { Image key; int next,depth; };
vector<Closed> db;
int head[1<<20];
struct Lookup{
    Image key={};U bucket;
    Lookup(const Frame &p){
        U degrees[13],extra[13]={};
        int permutation[13],unit[13];
        for(int i=0;i<N;++i){
            degrees[i]=scatter(173+p.count[i]);
            permutation[i]=i;
        }
        for(int j=0;j<p.n;++j){
            U label=0;
            for(U w=p.row[j];w;)label+=degrees[take(w)];
            label=scatter(label);
            for(U w=p.row[j];w;)extra[take(w)]+=label;
        }
        sort(permutation,permutation+13,[&](int a,int b){
            if(p.count[a]!=p.count[b])return p.count[a]<p.count[b];
            return extra[a]!=extra[b]?extra[a]<extra[b]:a<b;
        });
        for(int i=0;i<N;++i)unit[permutation[i]]=1<<i;
        for(int i=0;i<p.n;++i){
            U row=0;
            for(U w=p.row[i];w;)row|=unit[take(w)];
            int idx=numberOf[row];
            key[idx/32]|=1u<<(idx%32);
        }
        U h=0;
        for(U w:key)h=(h^w)*16777619u;
        bucket=scatter(h)%(1<<20);
    }
    bool previous(int d)const{
        for(int i=head[bucket];i;i=db[i-1].next){
            auto &entry=db[i-1];
            if(entry.depth<=d&&entry.key==key)return true;
        }
        return false;
    }
    void close(int d)const{
        need(db.size()<db.capacity(),"memo capacity");
        db.push_back({key,head[bucket],d});head[bucket]=db.size();
    }
};
using Bans=array<U,N>;
long limit; clock_t started;
double elapsed(){return double(clock()-started)/CLOCKS_PER_SEC;}
void stats(){
    cout<<"nodes "<<nodes<<" closed "<<db.size()<<" seconds "<<elapsed()<<endl;
    long long total=0;
    for(int i=0;i<OPEN;++i){cout<<names[i]<<" "<<stat[i]<<" ";total+=stat[i];}
    cout<<"total "<<total<<endl;
    cout<<"by depth";for(int i:atDepth)cout<<" "<<i;cout<<endl;
    cout<<"small instances "<<Minor::trials<<" misses "<<Minor::miss<<endl;
}

