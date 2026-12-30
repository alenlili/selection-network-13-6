// One worker. No dependency on producer, L1 code, graph reader or Python indexer.
#include <array>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=uint64_t;
using B=uint8_t;
void need(bool p,const char* why){if(!p){fprintf(stderr,"FAILED %s\n",why);exit(1);}}
void limit(){need(clock()<900.*CLOCKS_PER_SEC,"time limit");}
struct Nat{
    static const unsigned base=1000000000;
    unsigned x[4]={};
    void add(const Nat& v){
        unsigned c=0;
        for(int i=0;i<4;i++){unsigned t=x[i]+v.x[i]+c; c=t>=base;x[i]=t-c*base;}
        need(!c,"overflow");
    }
    void print()const{
        int i=3;while(i&&!x[i])--i;
        printf("%u",x[i]);while(i)printf("%09u",x[--i]);
    }
};
struct Arc{
    B a,b,dst[3],perm[6];
    int to()const{return dst[0]+256*dst[1]+65536*dst[2];}
    int at(int i)const{return (perm[i/2]>>(i%2*4))&15;}
};
int n,k,m,root;
vector<Arc> E;
vector<unsigned> from,active;
vector<int> depth;
int word[2048],id[2048],rows;
void push(int u,int v,int a,int b,int *p){
    need(E.size()<18000000 && 0<=v&&v<u&&0<=a&&a<b&&b<n,"arc");
    Arc e={B(a),B(b),{B(v),B(v>>8),B(v>>16)},{}};
    unsigned used=0;
    for(int i=0;i<n;i++){
        need(0<=p[i]&&p[i]<n,"permutation bounds");
        used|=1<<p[i];e.perm[i/2]|=p[i]<<(i%2*4);
    }
    need(used==(1u<<n)-1,"permutation duplicate");
    E.push_back(e);
}
void load(const char* name){
    FILE* f=fopen(name,"rb");need(f,"open");char line[512],extra;
    need(fgets(line,sizeof line,f)&&sscanf(line,"%d%d%d%d %c",&n,&k,&m,&root,&extra)==4,"header");
    bool bin=m==21;
    need((bin&&n==10&&k==5)||((n==10||n==11)&&m==3*n-10&&(k==4||k==5)),"task");
    need(root>0&&root<=1700000,"root");
    from.resize(root+2);
    active.resize(root+1);
    depth.assign(root+1,-1);
    E.reserve(bin?10500000:root*11+100);
    int p[11];
    if(bin){
        for(int u=1;u<=root;u++){
            from[u]=E.size();int z=getc(f);need(z>0&&z<=45,"degree");
            while(z--){
                B r[10];need(fread(r,1,10,f)==10&&r[3]==0,"binary record");
                for(int j=0;j<10;j++)p[j]=(r[5+j/2]>>(4-4*(j%2)))&15;
                push(u,r[0]+256*r[1]+65536*r[2],r[4]/16,r[4]%16,p);
            }
        }
        need(getc(f)==EOF,"trailing data");
    }else{
        int last=0;
        while(fgets(line,sizeof line,f)){
            char* s=line;
            auto num=[&](){while(*s==' ')++s;need(*s>='0'&&*s<='9',"field");
                int a=0;while(*s>='0'&&*s<='9'){need(a<2000000,"oversized integer");a=10*a+*s++-'0';}return a;};
            int u=num(),v=num(),a=num(),b=num();
            for(int j=0;j<n;j++)p[j]=num();
            need(!s[strspn(s," \r\n")],"trailing field");
            need(u>=1&&u<=root&&u>=last&&u<=last+1,"text order");
            if(u>last){last=u;from[u]=E.size();}
            push(u,v,a,b,p);
        }
        need(last==root,"missing root");
    }
    need(feof(f)&&!ferror(f)&&fclose(f)==0,"file error");
    from[root+1]=E.size();
    for(int x=0;x<(1<<n);x++)if(__builtin_popcount(x)==k){word[rows]=x;id[x]=rows++;}
    printf("n=%d k=%d m=%d nodes=%d edges=%u\n",n,k,m,root+1,unsigned(E.size()));
}
struct Image{
    unsigned r[15]={};
    void mark(int w){int i=id[w];r[i/32]|=1u<<(i%32);}
    int list(int *buf)const{
        int c=0;
        for(int j=0;j<(rows+31)/32;j++)
            for(unsigned q=r[j];q;q&=q-1)buf[c++]=word[32*j+__builtin_ctz(q)];
        return c;
    }
};
void semantics(){
    vector<Image> X(root+1);
    for(int i=0;i<rows;i++)X[root].mark(word[i]);
    depth[root]=0;int nodes[24]={},edges[24]={},same[24]={},w[462];
    for(int u=root;u>=0;--u){
        if(!(u%16384))limit();
        int d=depth[u];need(d>=0&&d<=m&&((u==0)==(d==m)),"level or unreachable");
        int c=X[u].list(w);need(c>0&&((c==1)==(u==0)),"terminal");
        ++nodes[d];U seen=0;
        for(int j=1;j<c;j++)active[u]|=w[j]^w[0];
        for(unsigned h=from[u];h<from[u+1];h++){
            const Arc& e=E[h];int v=e.to(),a=1<<e.a,b=1<<e.b;
            U key=U(1)<<(e.b*(e.b-1)/2+e.a);
            need(!(seen&key),"repeated unordered pair");seen|=key;
            int map[11];for(int i=0;i<n;i++)map[i]=1<<e.at(i);
            Image next;bool ab=false,ba=false;
            for(int j=0;j<c;j++){
                int z=w[j],y=0;
                if((z&(a|b))==a){ab=true;z^=a|b;}else if((z&(a|b))==b)ba=true;
                for(;z;z&=z-1)y|=map[__builtin_ctz(z)];
                next.mark(y);
            }
            need(ab&&ba,"ineffective");
            if(depth[v]<0){X[v]=next;depth[v]=d+1;}
            need(depth[v]==d+1&&!memcmp(&X[v],&next,sizeof next),"merge disagreement");
            ++edges[d];
            int size=0;for(unsigned z:next.r)size+=__builtin_popcount(z);
            same[d]+=size==c;
        }
    }
    printf("depth nodes edges equal_cardinality_edges\n");
    for(int i=0;i<=m;i++)printf("%d %d %d %d\n",i,nodes[i],edges[i],same[i]);
    vector<Nat> paths(root+1);paths[0].x[0]=1;
    for(int u=1;u<=root;u++)
        for(unsigned j=from[u];j<from[u+1];j++)paths[u].add(paths[E[j].to()]);
    printf("P=");paths[root].print();printf(" time=%.2f\n",double(clock())/CLOCKS_PER_SEC);fflush(stdout);
}
#ifndef COUNT
int main(int argc,char** argv){need(argc==2,"argument");load(argv[1]);semantics();}
#endif
