/* Verify the 13-wire three-sorter subfamily without testing completeness.
   The only input file is the decompressed sorted3.graph from L3. */
#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
using namespace std;
using U=uint64_t;
using P=array<unsigned char,13>;
using Word=uint16_t;
using Rows=vector<Word>;
const int root=219430, n=13;
struct Edge{ int v,i,j; P to; };
struct Node{
    Rows rows;
    vector<Edge> go;
    int left=-1;
    const Edge *find(int i,int j)const{
        if(i>j)swap(i,j);
        for(auto &e:go)if(i==e.i&&j==e.j)return &e;
        return nullptr;
    }
};
vector<Node> g(root+1);
void need(bool b,const char *s){if(!b)throw runtime_error(s);}
int number(FILE *f){
    int x=-1;
    need(fscanf(f,"%d",&x)==1,"parse");
    return x;
}
void readgraph(const char* file){
    auto f=fopen(file,"r");need(f,"open");
    need(number(f)==n && number(f)==6 && number(f)==27 && number(f)==root,"header");
    for(int t=0;t<1028027;t++){
        int u=number(f);Edge e;
        e.v=number(f);e.i=number(f);e.j=number(f);
        need(0<=e.v && e.v<u && u<=root && 0<=e.i && e.i<e.j && e.j<n,"edge");
        need(!g[u].find(e.i,e.j),"duplicate");
        unsigned s=0;
        for(auto &x:e.to){
            int y=number(f);need(0<=y&&y<n,"map");x=y;s|=1<<x;
        }
        need(s==8191,"bijection");g[u].go.push_back(e);
    }
    char c;
    need(fscanf(f," %c",&c)==EOF&&feof(f)&&!ferror(f),"trailing input");
    fclose(f);
}
void verify(){
    auto &r=g[root];r.left=27;
    for(int x=0;x<8192;x++)
        if(__builtin_popcount(x)==6 && ((x&7)==0||(x&7)==4||(x&7)==6||(x&7)==7))r.rows.push_back(x);
    need(r.rows.size()==792,"root image");
    U squares=0,steps=0,arcs=0;int seen[8192]={};
    for(int u=root;u>=0;--u){
        auto &p=g[u];
        need(p.left>=0 && !p.rows.empty() && (p.left==0)==(u==0) &&
             (p.rows.size()==1)==(u==0) && p.go.empty()==(u==0),"reach or terminal");
        for(auto &a:p.go){
            ++arcs;
            auto &q=g[a.v];
            int mask=(1<<a.i)|(1<<a.j);
            unsigned used=0; P back;
            for(int k=0;k<n;k++)back[a.to[k]]=k;
            Rows fresh;
            if(q.left<0)q.left=p.left-1;
            need(q.left+1==p.left,"depth");
            for(int x:p.rows){
                if((x&mask)==(1<<a.i)){used|=1;x^=mask;}
                else if((x&mask)==(1<<a.j))used|=2;
                int y=0;
                for(int b=x;b;b&=b-1)y|=1<<a.to[__builtin_ctz(b)];
                if(seen[y]!=int(arcs)){fresh.push_back(y);seen[y]=int(arcs);}
                ++steps;
            }
            need(used==3,"redundant");
            sort(fresh.begin(),fresh.end());
            if(q.rows.empty())q.rows.swap(fresh);
            else need(q.rows==fresh,"inconsistent full image");
            for(auto &b:q.go){
                int i=back[b.i],j=back[b.j];
                if(mask&((1<<i)|(1<<j)))continue;
                auto c=p.find(i,j);need(c,"missing disjoint first gate");
                need(g[c->v].find(c->to[a.i],c->to[a.j]),"missing disjoint second gate");
                ++squares;
            }
        }
    }
    cout<<"vertices "<<g.size()<<" edges "<<arcs<<" rows checked "<<steps
        <<" ordered disjoint squares "<<squares<<endl;
}
// The next functions compute relabeling INVARIANTS, not canonical names.
// Only separation of the present and absent sets of invariants may pass.
// A collision can fail the check. Invariants are never used to assert equality.
U mix(U x){
    x ^= x>>29;x*=0x9e3779b97f4a7c15ULL;
    x ^= x>>31;x*=0xd6e8feb86659fd93ULL;return x^(x>>32);
}
struct Signature{
    U h,c[n],both[n][n];
    Signature(const Node &p,int i0=-1,int i1=-1){
        fill(c,c+n,1);
        if(i0>=0){c[i0]=5;c[i1]=13;}
        for(int k=0;k<(i0>=0?7:3);k++){
            U v[n]={};
            for(int x:p.rows){
                U t=0;
                for(int s=x;s;s&=s-1)t+=c[__builtin_ctz(s)];
                t=mix(t);
                for(int s=x;s;s&=s-1)v[__builtin_ctz(s)]+=t;
            }
            for(int i=0;i<n;++i)c[i]=mix(c[i]*37+v[i]);
        }
        for(auto &a:both)fill(a,a+n,0);
        h=mix(p.left);
        for(int x:p.rows){
            U t=0;
            for(int s=x;s;s&=s-1)t+=c[__builtin_ctz(s)];
            t=mix(t);h+=t;
            for(int s=x;s;s&=s-1)for(int w=s&(s-1);w;w&=w-1)
                both[__builtin_ctz(s)][__builtin_ctz(w)]+=t;
        }
    }
    U key(int i,int j)const{
        return mix(h+17*both[i][j]+mix(c[i]+c[j])+5723*(c[i]^c[j]));
    }
};
U refined(const Node &v,int i,int j){
    return min(Signature(v,i,j).key(i,j),Signature(v,j,i).key(i,j));
}
struct Mark{int v,i,j;};
void equivariance(){
    unordered_multimap<U,Mark> positive;
    positive.reserve(1500000);
    for(int u=1;u<=root;u++){
        auto &v=g[u];
        Signature s(v);
        for(auto &a:v.go)positive.emplace(s.key(a.i,a.j),Mark{u,a.i,a.j});
    }
    U miss=0,bad=0,extra=0;
    for(int u=root;u>=0;--u){
        auto &v=g[u];
        Signature s(v);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!v.find(i,j)){
            ++miss;
            auto a=positive.equal_range(s.key(i,j));
            if(a.first!=a.second){
                ++extra;
                U h=refined(v,i,j);
                for(auto t=a.first;t!=a.second;++t){
                    Mark m=t->second;
                    if(refined(g[m.v],m.i,m.j)==h && ++bad<=10)
                        cerr<<"ambiguous "<<u<<" "<<i<<" "<<j<<" / "<<m.v<<" "<<m.i<<" "<<m.j<<endl;
                }
            }
        }
    }
    cout<<"positive pairs "<<positive.size()<<" absent pairs "<<miss<<" refined "<<extra<<" ambiguous "<<bad<<endl;
    need(!bad,"refinement required");
}
struct Position{
    int u=root;
    P names={0,1,2,3,4,5,6,7,8,9,10,11,12};
    bool gate(int a,int b){
        auto e=g[u].find(names[a],names[b]);if(!e)return false;
        if(names[a]>names[b])swap(names[a],names[b]);
        for(auto &z:names)z=e->to[z];
        u=e->v;return true;
    }
    bool block(int i,bool b){
        return gate(i,i+1)&&(b?(gate(i+1,i+2)&&gate(i,i+1)):(gate(i,i+2)&&gate(i+1,i+2)));
    }
};
void blocks(){
    for(int b=0;b<2;b++){
        Position p;
        need(p.block(3,b),"missing second sorter");
        cout<<"second block "<<b<<" vertex "<<p.u;
        for(int c=0;c<2;c++){
            Position q=p;
            need(!q.block(6,c),"third sorter listed");
        }
        cout<<" no third block"<<endl;
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    readgraph(argv[1]);verify();blocks();equivariance();
    cout<<"PASS closed subfamily (no completeness claim)"<<endl;
}
