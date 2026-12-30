// Recover the entire successful transition DAG from an L1 12-wire proof tree.
// Same deterministic column ordering as L1 check.cpp::keyOf. A match always
// compares the entire normalized row set. No dead search branches get replayed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=uint32_t;
using H=uint16_t;
using Rows=std::vector<H>;
using Order=std::array<uint8_t,12>;
void need(bool x,const char* why){if(!x)throw std::runtime_error(why);}
int k,rankof[4096],expanded=0;
struct Key{
    std::array<U,29> bits;
    int depth;
    bool operator==(const Key& y)const{return depth==y.depth&&bits==y.bits;}
};
struct Hash{
    size_t operator()(const Key& x)const{
        U h=x.depth;
        for(U w:x.bits)h=(h+w)*0x9e3779b9u;
        return h^(h>>16);
    }
};
struct Node{
    Rows image;
    Order ord;
    int depth;
};
std::deque<Node> nodes;
std::unordered_map<Key,int,Hash> lookup;
U mix(U a){
    a=(a^(a>>16))*0x7feb352dU;
    a=(a^(a>>15))*0x846ca68bU;
    return a^(a>>16);
}
U salts[925];
static unsigned char possible[1<<21];
Key label(const Rows& image,int depth,Order& ord,bool installing=false){
    int cnt[12]={};U color[12]={};
    for(int z:image)for(int y=z;y;y&=y-1)++cnt[__builtin_ctz(y)];
    U fp=U(depth)*0x517cc1b7u;
    for(int c:cnt)fp+=salts[c];
    fp=mix(fp);
    unsigned bit=1u<<(fp&7);unsigned char& slot=possible[(fp>>3)&((1u<<21)-1)];
    if(installing)slot|=bit;
    else if(!(slot&bit))return Key{{},-1};
    for(int z:image){
        U h=0;
        for(int y=z;y;y&=y-1)h+=salts[cnt[__builtin_ctz(y)]];
        h=mix(h);
        for(int y=z;y;y&=y-1)color[__builtin_ctz(y)]+=h;
    }
    for(int i=0;i<12;i++)ord[i]=i;
    std::sort(ord.begin(),ord.end(),[&](int a,int b){
        if(cnt[a]!=cnt[b])return cnt[a]<cnt[b];
        if(color[a]!=color[b])return color[a]<color[b];
        return a<b;
    });
    int mask[12];
    for(int j=0;j<12;j++)mask[ord[j]]=1<<j;
    Key out{};out.depth=depth;
    for(int z:image){
        int f=0;for(int y=z;y;y&=y-1)f|=mask[__builtin_ctz(y)];
        int r=rankof[f];out.bits[r>>5]|=1u<<(r&31);
    }
    return out;
}
void remember(const Rows& y,int d){
    Order order{};
    Key key=label(y,d,order,true);
    int u=int(nodes.size());
    need(lookup.emplace(key,u).second,"repeated successful key");
    nodes.push_back({y,order,d});
}
bool apply(const Rows& image,int a,int b,Rows& dst){
    static U stamp[4096]={},time=0;
    need(++time!=0,"stamp overflow");
    dst.clear();int x=1<<a,y=1<<b;bool left=false,right=false;
    for(int z:image){
        if((z&(x|y))==x){z^=x|y;left=true;}
        else if((z&(x|y))==y)right=true;
        if(stamp[z]!=time){dst.push_back(H(z));stamp[z]=time;}
    }
    return left&&right;
}

std::vector<uint8_t> proof;
size_t cur=7;
void parse(const Rows& rows,int d){
    ++expanded;
    Rows next;
    for(;;){
        need(cur<proof.size(),"truncated");
        int token=proof[cur++];
        if(token==0||token==255){
            if(token)remember(rows,d);
            return;
        }
        int a=token/16,b=token%16;
        need(d<25&&a<b&&b<12&&apply(rows,a,b,next),"invalid expanded edge");
        parse(next,d+1);
    }
}
void export_graph(const char* file){
    if(FILE* prev=std::fopen(file,"rb")){
        std::fclose(prev);throw std::runtime_error("destination exists");
    }
    FILE *out=std::fopen(file,"wb");need(out,"open graph");
    std::fprintf(out,"12 %d 26 %u\n",k,unsigned(nodes.size()-1));
    Rows target;int count=0;
    for(unsigned u=1;u<nodes.size();u++){
        const auto& z=nodes[u];int found=0;
        for(int a=0;a<12;a++)for(int b=a+1;b<12;b++){
            if(!apply(z.image,a,b,target))continue;
            Order ord{},perm{};
            Key key=label(target,z.depth+1,ord);
            if(key.depth<0)continue;
            auto it=lookup.find(key);
            if(it==lookup.end())continue;
            int v=it->second;
            for(int j=0;j<12;j++)perm[ord[j]]=nodes[v].ord[j];
            char row[160];
            int size=std::sprintf(row,"%u %d %d %d",u,v,a,b);
            for(int j=0;j<12;j++){
                row[size++]=' ';
                if(perm[j]>=10)row[size++]='1';
                row[size++]=char('0'+perm[j]%10);
            }
            row[size++]='\n';
            need(std::fwrite(row,1,size,out)==size_t(size),"edge write");
            ++count;++found;
        }
        need(found,"orphaned live prefix");
    }
    need(!std::ferror(out)&&!std::fclose(out),"graph close");
    std::cout<<"nodes "<<nodes.size()<<" edges "<<count<<std::endl;
}
int main(int argc,char** argv){
    try{
        need(argc==3,"usage: recover u12_k.tree new.graph");
        std::ifstream f(argv[1],std::ios::binary);need(bool(f),"open L1 tree");
        proof.assign(std::istreambuf_iterator<char>(f),std::istreambuf_iterator<char>());
        need(!f.bad()&&proof.size()>=8,"tree read");
        k=proof[5];
        need(proof[0]=='T'&&proof[1]=='1'&&proof[2]=='4'&&proof[3]==1&&proof[4]==12&&
             (k==5||k==6)&&proof[6]==26,"tree header");
        Rows root;
        for(int y=0;y<4096;y++)if(__builtin_popcount(y)==k){
            rankof[y]=int(root.size());root.push_back(H(y));
        }
        for(int j=0;j<=924;j++)salts[j]=mix(173+j);
        remember(Rows{root.back()},26);
        parse(root,0);
        need(cur==proof.size()&&nodes.back().depth==0,"missing root");
        std::cout<<"k "<<k<<" expanded "<<expanded<<" live "<<nodes.size()-1<<std::endl;
        export_graph(argv[2]);
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 2;}
}
