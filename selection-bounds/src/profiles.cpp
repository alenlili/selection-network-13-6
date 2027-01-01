/* Recover the L1 necessary profiles *only* from its published trees.
   L1 proves the coverage of every live profile. This extracts data; it
   does not by itself certify the L1 tree's proof rules. */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <array>
#include <set>
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
u32 salts[1717];
u32 mix32(u32 z){
    z^=z>>16;z*=0x7feb352dU;z^=z>>15;z*=0x846ca68bU;z^=z>>16;return z;
}
using Img=array<int,924>;
struct Layer{Img r;int sz;};
Layer stack_t[27];
set<pair<int,u64>> profiles;
static int expanded;
void add(int d,const Layer& L){
    int cols[12]={};
    for(int j=0;j<L.sz;++j)for(int i=0;i<12;++i)if((L.r[j]>>i)&1)++cols[i];
    u32 a=salts[L.sz],b=salts[1716-L.sz];
    for(int i:cols){a+=salts[i];b+=salts[1716-i];}
    profiles.emplace(d,(u64(a)<<32)|b);
}
void walk(FILE *f,int d){
    if(d>=26)abort();
    ++expanded;
    Layer &x=stack_t[d];
    while(true){
        int t=fgetc(f);
        if(t==EOF)abort();
        if(!t||t==255){
            if(t)add(d,x);
            return;
        }
        int i=t/16,j=t%16;
        if(i>=j||j>=12)abort();
        Layer& y=stack_t[d+1];
        y.sz=0;
        int mask=(1<<i)|(1<<j);
        static int seen[4096],stamp;
        ++stamp;
        for(int p=0;p<x.sz;++p){
            int v=x.r[p];
            if((v&mask)==(1<<i))v^=mask;
            if(seen[v]!=stamp){seen[v]=stamp;y.r[y.sz++]=v;}
        }
        walk(f,d+1);
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int k=atoi(argv[1]);if(k!=5&&k!=6)return 2;
    FILE*f=fopen(argv[2],"rb");
    if(!f)return 2;
    for(int t:{int('T'),int('1'),int('4'),1,12,k,26})if(fgetc(f)!=t)return 3;
    for(u32 i=0;i<=1716;++i)salts[i]=mix32(i+173);
    for(int v=0;v<4096;++v)if(__builtin_popcount(v)==k)stack_t[0].r[stack_t[0].sz++]=v;
    walk(f,0);
    if(fgetc(f)!=EOF||ferror(f)||fclose(f))return 3;
    Layer end={};end.r[0]=(1<<k)-1;end.sz=1;add(26,end);
    if(expanded!=(k==6?10280:286748)||profiles.size()!=(k==6?2121:135904))return 4;
    printf("k=%d expanded=%d profiles=%u\n",k,expanded,unsigned(profiles.size()));
    if(FILE* prior=fopen(argv[3],"r")){fclose(prior);return 5;}
    FILE*out=fopen(argv[3],"wb");
    if(!out)return 5;
    for(auto p:profiles)fprintf(out,"%d %08x %08x\n",p.first,u32(p.second>>32),u32(p.second));
    if(ferror(out)||fclose(out))return 5;
}
