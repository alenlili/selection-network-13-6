// Test transformed low-chain witnesses without classifying or dividing the input file.
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <algorithm>
using namespace std;
void need(bool b){if(!b)abort();}
int uses[73],other[73],lo[73],hi[73],leftPort[30],rightPort[30];
int treesize(int q){
    if(q<13)return 1;
    if(!(q&1))return 0; // high output
    int j=(q-13)/2;
    int a=treesize(leftPort[j]);if(!a)return 0;
    int b=treesize(rightPort[j]);return b?a+b:0;
}
struct Subtree{int mask,units,nodes;};
Subtree trace(int q){
    if(q<13)return {1<<q,1,0};
    int j=(q-13)/2,a=leftPort[j],b=rightPort[j];
    if(q&1){
        if(a>=13||b>=13)return {};
        return {(1<<a)|(1<<b),0,0};
    }
    auto x=trace(a),y=trace(b);
    if(!x.mask||!y.mask||(x.mask&y.mask)||!(x.units+y.units))return {};
    return {x.mask|y.mask,x.units+y.units,1+x.nodes+y.nodes};
}
unsigned counts[7][13],opponents=0,pairCount[13];
void check(unsigned char *code){
    need(code[0]==1&&code[1]==2&&code[2]==3);
    code[1]=0x23;code[2]=0x02;
    int w[13],width=0;
    for(int i=0;i<13;i++)w[i]=i;
    fill_n(uses,73,-1);
    for(int j=0;j<30;j++){
        int i=code[j]>>4,k=code[j]&15;
        need(i<k&&k<13);
        int a=w[i],b=w[k];leftPort[j]=a;rightPort[j]=b;other[a]=b;other[b]=a;
        width+=(a<13&&b<13);
        uses[a]=uses[b]=j;
        w[i]=lo[a]=lo[b]=13+2*j;
        w[k]=hi[a]=hi[b]=14+2*j;
    }
    int mask=0,result=-1;
    for(int i=0;i<13;i++){
        int d=0,opp[4]={};
        for(int p=i;uses[p]>=0;p=hi[p]){need(d<4);opp[d++]=other[p];}
        if(d==4){
            need(treesize(opp[0])==1&&treesize(opp[1])==1&&treesize(opp[2])==0);
                        int v=hi[opp[2]];auto root=trace(v);
            if(root.mask)need(root.nodes==4&&root.units==5);
            need(result<0||result==bool(root.mask));result=bool(root.mask);
            mask|=1<<i;opponents++;
        }
        d=0;for(int p=i;uses[p]>=0;p=lo[p])d++;
        need(d<=3);
    }
    need((mask==0||mask==3||mask==12)&&width>=1&&width<=6);
    ++counts[width][mask];if(result==1)pairCount[mask]++;
}
int main(int argc,char** argv){
    need(argc==2);FILE *f=fopen(argv[1],"rb");need(f);
    unsigned char z[30];
    for(unsigned i=0;i<1227264;i++){
        need(fread(z,1,30,f)==30);check(z);
        if(!(i%16384))need(clock()<120.*CLOCKS_PER_SEC);
    }
    need(fgetc(f)==EOF&&feof(f)&&!ferror(f)&&!fclose(f));
    unsigned total=0,h=0;
    for(int d=1;d<=6;d++)for(int m:{0,3,12})if(counts[d][m]){
        printf("width=%d Hmask=%d count=%u\n",d,m,counts[d][m]);
        total+=counts[d][m];if(m)h+=counts[d][m];
    }
    need(total==1227264&&opponents==2*h);
    printf("VERIFIED records=%u H=%u H_inputs=%u meet3=%u meet12=%u intersection_before_quotient=%u\n",total,h,opponents,pairCount[3],pairCount[12],pairCount[3]+pairCount[12]);
}

