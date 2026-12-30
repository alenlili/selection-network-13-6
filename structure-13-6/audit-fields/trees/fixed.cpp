// Direct invariant-matching sum in the coordinate system at the query root.
// Input: graph path, then rows of u, forbidden-mask, 13 images. No other code dependencies.
#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cassert>
#include <unordered_map>
#include <vector>
#include <cstdint>
#include <ctime>
using namespace std;
using B=uint8_t; using P=array<B,13>; using U=uint64_t; using L=int64_t;
const int all=(1<<13)-1;
struct Edge {int to; P p; B low,hi;};
struct Node {int active=0;vector<Edge> v;int ix[13][13]={};};
vector<Node> graph;
P id;
struct Pair {int a,b;};
struct Orbit {int mask=0,n=0;Pair gate[6];};
struct Key{U q;int u;bool operator==(const Key& y)const{return u==y.u&&q==y.q;}};
struct Hash {size_t operator()(Key k)const{return (k.q^(k.q>>23))+(U(k.u)*0xc81732abd325ab19ULL);}};
unordered_map<Key,L,Hash> mem;
U terms=0;
void valid(P p){int s=0;for(int x:p){assert(x<13);s|=1<<x;}assert(s==all);}
L countfix(int,P);
struct Sum {
    Orbit choices[78];int total=0;
    L ans=0;
    void subsets(int start,int used,int u,P at,P sig,int sign){
        for(int r=start;r<total;r++){
            const Orbit& o=choices[r];if(o.mask&used)continue;
            P pos=at,moved=sig;int w=u;
            for(int j=0;j<o.n;j++){
                Pair z=o.gate[j],next=o.gate[(j+1)%o.n];
                int index=graph[w].ix[pos[z.a]][pos[z.b]];
                if(!index){w=-1;break;}
                const Edge& e=graph[w].v[index-1];
                for(auto& v:pos)v=e.p[v];
                pos[z.a]=e.p[e.low];pos[z.b]=e.p[e.hi];
                moved[z.a]=next.a;moved[z.b]=next.b;
                w=e.to;
            }
            if(w<0)continue;
            P child=id;
            for(int i=0;i<13;i++)child[pos[i]]=pos[moved[i]];
            L add=countfix(w,child);
            assert(!__builtin_add_overflow(ans,sign*add,&ans));
            assert(++terms<90000000);
            if((terms&65535)==0)assert(double(clock())/CLOCKS_PER_SEC<400);
            subsets(r+1,used|o.mask,w,pos,moved,-sign);
        }
    }
    L sum(int u,const P& sig,int allowed){
        // A feasible invariant matching is a subset of disjoint orbits of viable first gates.
        for(auto& e:graph[u].v){
            int a=min(e.low,e.hi), b=max(e.low,e.hi);
            int x=a,y=b;Orbit tmp;
            do{
                int mask=(1<<x)|(1<<y);
                if((tmp.mask&mask)||(mask&~allowed)||x<a||(x==a&&y<b)){tmp.n=0;break;}
                tmp.mask|=mask;tmp.gate[tmp.n++]={x,y};
                int m=sig[x],n=sig[y];x=min(m,n);y=max(m,n);
            }while(x!=a||y!=b);
            if(tmp.n)choices[total++]=tmp;
        }
        subsets(0,0,u,id,sig,1);
        assert(ans>=0);return ans;
    }
};
L countfix(int u,P p){
    if(!u)return 1;
    U key=0;
    for(int i=0;i<13;i++){
        if(!(graph[u].active>>i&1))p[i]=i;
        key=key*16+p[i];
    }
    valid(p);Key code{key,u};
    auto it=mem.find(code);if(it!=mem.end())return it->second;
    assert(mem.size()<1200000);
    L total=Sum().sum(u,p,all);
    mem.emplace(code,total);
    return total;
}
int main(int argc,char** argv){
    assert(argc==2);
    for(int i=0;i<13;i++)id[i]=i;
    ifstream f(argv[1]);
    int n,k,m,root,u,a,b,v;
    assert(f>>n>>k>>m>>root);assert(n==13&&k==6&&m==27&&root<40000);
    graph.resize(root+1);
    while(f>>u>>v>>a>>b){
        assert(v>=0&&u>v&&u<=root&&0<=a&&a<13&&0<=b&&b<13&&a!=b);
        P p;for(auto& x:p){int i;assert(f>>i);x=i;}valid(p);
        Node& y=graph[u];assert(y.ix[a][b]==0);
        y.v.push_back({v,p,B(a),B(b)});y.ix[a][b]=y.ix[b][a]=y.v.size();
        y.active|=(1<<a)|(1<<b);
    }
    assert(f.eof());
    for(int j=1;j<=root;j++){
        // Some live lines become available only after additional gates.
        for(auto& e:graph[j].v){
            int support=(1<<e.low)|(1<<e.hi);
            for(int i=0;i<13;i++)if(graph[e.to].active>>e.p[i]&1)support|=1<<i;
            graph[j].active|=support;
        }
        for(auto& e:graph[j].v){
            int support=(1<<e.low)|(1<<e.hi);
            for(int i=0;i<13;i++)if(graph[e.to].active>>e.p[i]&1)support|=1<<i;
            assert(graph[j].active==support);
        }
    }
    int mask,q=0;
    while(cin>>u>>mask){
        P sig;for(auto& x:sig){int i;assert(cin>>i);x=i;}valid(sig);
        assert(u<=root&&u>=0);
        for(int j=0;j<13;j++)assert(((mask>>j)^(mask>>sig[j]))%2==0);
        L value=countfix(u,sig);
        if(mask)value-=Sum().sum(u,sig,mask);
        assert(value>=0);cout<<value<<'\n';++q;
    }
    assert(cin.eof());
    cerr<<"verified queries "<<q<<" memo "<<mem.size()<<" terms "<<terms<<"\n";
}

