// Stand-alone verification of packed canonical lists. No graph, generator,
// prefix profile, or Burnside code is used. n=12,k=6 or n=13,k=6 with a low star.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
using U=uint64_t;
unsigned record=0;
int n,m,cut,words;
constexpr int W=54;
uint32_t init[13][W],ones[W];
struct Gate {int l,h;};
struct Level {int size,offset;unsigned list[7];};
struct Key{
    int d;
    unsigned data[64];
    int used;
    bool operator<(const Key& b)const{
        if(d!=b.d)return d<b.d;
        return std::lexicographical_compare(data,data+used,b.data,b.data+b.used);
    }
};
static void check(bool test,const char *reason){if(!test)throw std::runtime_error(reason);}
void initInputs(){
    int count=0;
    for(int i=0;i<(1<<n);i++)if(__builtin_popcount(i)==6){
        unsigned x=1u<<(count%32);
        for(int a=0;a<n;a++)if(i>>a&1)init[a][count/32]|=x;
        ones[count/32]|=x;++count;
    }
    check(count==(n==12?924:1716),"weight layer");
    words=(count+31)/32;
}

int autOrder(const Level* levels,int height,int d){
    // Try every ordering of additional roots from scratch. Compare only
    // against the recorded layers. A tie through the final row is an automorphism.
    int order[7],ways=0;
    for(int i=0;i<d;i++)order[i]=i;
    do{
        int port[65];for(int j=0;j<=2*cut;j++)port[j]=j;
        for(int i=0;i<d;i++){
            port[2*(i+cut)+1]=2*(order[i]+cut)+1;
            port[2*(i+cut)+2]=2*(order[i]+cut)+2;
        }
        bool tie=true;
        for(int t=1;t<=height&&tie;t++){
            const Level& row=levels[t];
            unsigned moved[7];
            for(int j=0;j<row.size;j++){
                int a=port[row.list[j]>>8],b=port[row.list[j]&255];
                if(a>b)std::swap(a,b);
                moved[j]=unsigned(a<<16|b<<8|j);
            }
            std::sort(moved,moved+row.size);
            for(int j=0;j<row.size;j++){
                unsigned p=moved[j]>>8;
                check(p>=row.list[j],"noncanonical numbering");
                if(p>row.list[j]){tie=false;break;}
                int q=row.offset+(moved[j]&255);
                port[2*q+1]=2*(row.offset+j)+1;
                port[2*q+2]=2*(row.offset+j)+2;
            }
        }
        if(tie)++ways;
    }while(std::next_permutation(order,order+d));
    check(ways>0,"no identity");
    return ways;
}

struct Result{U count=0;};
using Signature=std::tuple<int,int,int,int,int,int,int,int,int,int>;
std::map<Signature,Result> results;
Key prior{};
void verify(const unsigned char* word){
    uint32_t c[13][W];std::memcpy(c,init,sizeof c);
    int p[13]={},depth[13]={},source[30]={},height=0,sourceCount=0;
    int low=0,hi=0,cross=0,lowFresh=0,hiShared=0,hiOther=0,both=0;
    bool paired[7][7]={};
    int inputs[30][2]={};
    if(cut)check(word[0]==1&&word[1]==2&&word[2]==3,"wrong star");
    for(int j=0;j<m;++j){
        int a=word[j]>>4,b=word[j]&15;
        check(a<b&&b<n,"endpoint");
        int h=std::max(depth[a],depth[b])+1;
        depth[a]=depth[b]=h;
        height=std::max(height,h);
        int l=std::min(p[a],p[b]),r=std::max(p[a],p[b]);
        inputs[j][0]=l;inputs[j][1]=r;
        if(h==1)source[j]=sourceCount++;
        if(h==2){
            if(!l){
                if(r&1){++lowFresh;if(cut)check(r==1,"extra low star start");}
                else if(cut&&r==2)++hiShared;
                else ++hiOther;
            }else{
                int x=source[(l-1)/2],y=source[(r-1)/2];
                if(paired[x][y])++both;
                paired[x][y]=true;
                if((l^r)&1)++cross;
                else if(l&1)++low;
                else ++hi;
            }
        }
        p[a]=2*j+1;p[b]=2*j+2;
        for(int i=0;i<words;i++){
            unsigned x=c[a][i],y=c[b][i];
            c[a][i]=x&y;c[b][i]=x|y;
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<words;j++)
        check(c[i][j]==(i<n-6?0:ones[j]),"selection condition");
    int d=sourceCount-(cut?1:0),offset=cut+d;
    for(int j=cut;j<offset;j++)check(!inputs[j][1],"late source");
    int age[65]={},level=0;
    Level rows[31]={};
    for(int j=offset;j<m;j++){
        int a=inputs[j][0],b=inputs[j][1];
        check(b>0,"new source");
        int t=1+std::max(age[a],age[b]);
        check(t==level||t==level+1,"out of layer order");
        level=t;age[2*j+1]=age[2*j+2]=t;
        Level& row=rows[t];unsigned value=unsigned(256*a+b);
        if(!row.size)row.offset=j;
        check(row.size<7&&(!row.size||row.list[row.size-1]<value),"unsorted layer");
        row.list[row.size++]=value;
    }
    int A=autOrder(rows,level,d);
    Key key{};key.d=d;
    for(int t=1;t<=level;t++){
        for(int j=0;j<rows[t].size;j++)key.data[key.used++]=rows[t].list[j];
        key.data[key.used++]=0;
    }
    check(record==1||prior<key,"duplicate or wrong order");prior=key;
    ++results[std::make_tuple(sourceCount,low,hi,cross,lowFresh,hiShared,hiOther,both,height,A)].count;
}

int main(int argc,char** argv){
    try{
        check(argc==4,"usage: checkpack 12|13 packed.bin max_records");
        n=std::atoi(argv[1]);check(n==12||n==13,"n");
        m=n==12?26:30;cut=n==12?0:3;initInputs();
        unsigned limit=unsigned(std::strtoul(argv[3],nullptr,10));check(limit>0,"limit");
        FILE* f=std::fopen(argv[2],"rb");check(f,"open");
        unsigned char word[30];size_t z;
        while(record<limit&&(z=std::fread(word,1,m,f))){
            check(z==unsigned(m),"short record");++record;
            verify(word);
        }
        bool complete=std::fgetc(f)==EOF;
        check(record>0&&!std::ferror(f)&&!std::fclose(f),"empty or read error");
        std::cout<<"d low high cross lowFresh hiStar hiOther double depth aut C\n";
        for(auto& item:results){
            auto p=item.first;
            std::cout<<std::get<0>(p)<<' '<<std::get<1>(p)<<' '<<std::get<2>(p)<<' '
                     <<std::get<3>(p)<<' '<<std::get<4>(p)<<' '<<std::get<5>(p)<<' '
                     <<std::get<6>(p)<<' '<<std::get<7>(p)<<' '<<std::get<8>(p)<<' '
                     <<std::get<9>(p)<<' '<<item.second.count<<'\n';
        }
        std::cout<<(complete?"COMPLETE":"LIMIT")<<" C "<<record<<std::endl;
        return 0;
    }catch(const std::exception& e){
        std::cerr<<"record "<<record<<": "<<e.what()<<std::endl;return 2;
    }
}
