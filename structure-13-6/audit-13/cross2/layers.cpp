// Independent earliest-layer orbit recursion. Run only on certified, complete
// graphs. No Burnside, inclusion-exclusion or counting topological orders here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N=13;
using Perm=array<unsigned char,N>;
using Group=vector<Perm>;
using Match=array<int,6>;
using Hist=array<uint64_t,4>;
using Mark=array<signed char,N>;
const Perm id={0,1,2,3,4,5,6,7,8,9,10,11,12};
struct Arc{int v,a,b;Perm p;};
vector<vector<Arc>> edges;
vector<int> active;
int readnum(istream& f){int n;if(!(f>>n))throw runtime_error("incomplete");return n;}
Perm readperm(istream& f){
    Perm p;for(auto &x:p)x=readnum(f);
    auto q=p;sort(q.begin(),q.end());assert(q==id);
    return p;
}
int image(int mask,const Perm &p){
    int r=0;for(int i=0;i<N;i++)if(mask>>i&1)r|=1<<p[i];return r;
}
void load(string name){
    ifstream f("../../structure/short/handoff/"+name+".graph");
    assert(readnum(f)==13&&readnum(f)==6);readnum(f);
    int root=readnum(f);edges.assign(root+1,{});active.assign(root+1,0);
    int u;
    while(f>>u){
        int v=readnum(f),a=readnum(f),b=readnum(f);
        edges[u].push_back({v,a,b,readperm(f)});
    }
    for(u=1;u<=root;u++)for(auto e:edges[u]){
        active[u]|=1<<e.a|1<<e.b;
        for(int i=0;i<N;i++)if(active[e.v]>>e.p[i]&1)active[u]|=1<<i;
    }
}
template<class T> T moveTo(const T &x,const Perm &p){
    T r;for(int i=0;i<N;i++)r[p[i]]=x[i];return r;
}
// 1=untouched input, 0=no path, +/-(1+d)=low/high of length d.
void touch(Mark &x,int a,int b,int &flags){
    int lo=0,hi=0;
    for(int i:{a,b}){
        int h=x[i];
        lo=max(lo,h);hi=max(hi,h==1?1:-h);
    }
    if(lo>=5||hi>=5)throw runtime_error("length exceeds four");
    x[a]=lo?lo+1:0;x[b]=hi?-hi-1:0;
    if(lo==4)flags|=2;
    if(hi==4)flags|=1;
}
struct State{
    int u,hot,flags;Mark x;
    bool operator==(const State &z)const{return u==z.u&&hot==z.hot&&flags==z.flags&&x==z.x;}
};
struct Hash{
    size_t operator()(const State &s)const{
        uint32_t h=s.u*0x9172c43fu+s.hot*37u+s.flags;
        for(auto a:s.x)h=(h+a)*16777619u;
        return h;
    }
};
unordered_map<State,Hist,Hash> memo;
unordered_map<int,bool> possible;
uint64_t work=0;
void tick(){
    ++work;if(work>250000000||(!(work%65536)&&clock()>900.0*CLOCKS_PER_SEC))throw runtime_error("budget");
}
// Every later gate descends from a gate of the last layer.
bool viable(int u,int hot){
    if(!u)return true;
    int k=u*8192+hot;
    auto h=possible.find(k);if(h!=possible.end())return h->second;
    tick();
    bool ok=false;
    for(auto e:edges[u]){
        int touched=(1<<e.a)|(1<<e.b);
        if((touched&hot)&&viable(e.v,image(hot|touched,e.p)&active[e.v])){ok=true;break;}
    }
    if(possible.size()<400000)possible[k]=ok;
    return ok;
}
void combine(Hist &z,const Hist &add){
    for(int i=0;i<4;i++){
        if(UINT64_MAX-z[i]<add[i])throw runtime_error("overflow");
        z[i]+=add[i];
    }
}
Group transport(const Group &G,const Perm &idx){
    Group H;
    for(const auto &p:G){
        Perm q;for(int i=0;i<N;i++)q[idx[i]]=idx[p[i]];
        H.push_back(q);
    }
    sort(H.begin(),H.end());H.erase(unique(H.begin(),H.end()),H.end());
    assert(!H.empty()&&H.front()==id);return H;
}
// Return false only if there is a strictly smaller matching.
// Stabilizer of the unordered matching acts by preserving output polarity.
bool least(const Match &M,int len,const Group &G,Group &H){
    for(const auto &p:G){
        Perm q=p;Match v={};
        for(int r=0;r<len;r++){
            int i=M[r]/16,j=M[r]%16;
            if(q[i]>q[j])swap(q[i],q[j]);
            v[r]=16*q[i]+q[j];
        }
        sort(v.begin(),v.begin()+len);
        if(v<M)return false;
        if(v==M)H.push_back(q);
    }
    return true;
}
Hist visit(State s,const Group &G);
void extend(Hist &out,int prev,const Group &G,State s,const Perm &idx,int used,Match M,int len){
    tick();
    Perm inv;for(int i=0;i<N;i++)inv[idx[i]]=i;
    for(auto &e:edges[s.u]){
        int i=inv[e.a],j=inv[e.b];if(i>j)swap(i,j);
        int mask=(1<<i)|(1<<j),code=16*i+j;
        if((used&mask)||!(prev&mask)||(len&&code<=M[len-1]))continue;
        M[len]=code;
        Perm next;for(int k=0;k<N;k++)next[k]=e.p[idx[k]];
        next[i]=e.p[e.a];next[j]=e.p[e.b];
        int f=s.flags;Mark x=s.x;touch(x,e.a,e.b,f);
        State t={e.v,image(used|mask,next)&active[e.v],f,moveTo(x,e.p)};
        if(G.size()==1)combine(out,visit(t,G));
        else{
            Group H;
            if(least(M,len+1,G,H))combine(out,visit(t,transport(H,next)));
        }
        // A nonminimal partial matching may still grow into a minimal one.
        if(len+1<6&&e.v)extend(out,prev,G,t,next,used|mask,M,len+1);
    }
}
Hist visit(State s,const Group &G){
    Hist out={};
    if(!s.u){out[s.flags]=1;return out;}
    if(!s.hot||!viable(s.u,s.hot))return out;
    for(int i=0;i<N;i++)if(!(active[s.u]>>i&1))s.x[i]=0;
    if(G.size()==1){
        auto h=memo.find(s);if(h!=memo.end())return h->second;
    }
    extend(out,s.hot,G,s,id,0,{},0);
    if(G.size()==1&&memo.size()<650000)memo[s]=out;
    return out;
}
int main(){
    try{
        for(string kind:{"x3","x2p","x2d"}){
            memo.clear();possible.clear();load(kind);
            ifstream f("seeds.txt");
            string k,S,label;int m,u;
            while(f>>k>>m>>S>>label>>u){
                Perm idx=readperm(f);
                Group G(readnum(f));for(auto &p:G)p=readperm(f);
                if(k!=kind)continue;
                int flags=0,prev=0;Mark x;x.fill(1);
                for(int i=0;i<m;i++)touch(x,2*i,2*i+1,flags);
                for(size_t i=0;i<S.size();i+=2){
                    int c=stoi(S.substr(i,2),nullptr,16),a=c/16,b=c%16;
                    touch(x,a,b,flags);prev|=1<<a|1<<b;
                }
                Hist h=visit({u,image(prev,idx)&active[u],flags,moveTo(x,idx)},transport(G,idx));
                cout<<kind<<" "<<m<<" "<<S<<" "<<label;
                for(auto z:h)cout<<" "<<z;
                cout<<endl;
            }
            cout<<"done "<<kind<<" work "<<work<<" cached "<<memo.size()<<" viability "<<possible.size()
                <<" seconds "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }catch(exception&e){cerr<<"STOP "<<e.what()<<endl;return 1;}
}
