/* Optional distribution by the position of the three marked inputs and by
   the strict ancestors of the final low-path comparator. Reads the stream
   of canonical low-star circuits from the classes branch. */
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
using namespace std;
using Key=array<int,9>;
int countbits(int v){return __builtin_popcount(unsigned(v));}
void require(bool ok,const char*why){if(!ok){cerr<<why<<"\n";exit(2);}}
int main(int argc,char**argv){
 require(argc==2,"expected star.bin");
 FILE* f=fopen(argv[1],"rb");require(f!=nullptr,"open star.bin");
 map<Key,int> tab;
 int total=0;
 unsigned char w[30];
 for(;total<1227264;total++){
  require(fread(w,1,30,f)==30&&w[0]==1&&w[1]==2&&w[2]==3,"record");
  int before[13]={},depth[13]={},src[13]={},kind[13]={};
  int support[13],anc[13]={};
  for(int i=0;i<13;i++)support[i]=1<<i;
  int source=0,second=0,relative=-1,base=0,base2=0,linked=0,size=0,marks=0;
  int mark=-1,delay=0;
  int peer[7]={},gates[7]={},hit[7]={};
  for(int d=0;d<30;d++){
   int i=w[d]>>4,j=w[d]&15;
   require(i<j&&j<13,"orientation");
   int level=1+max(before[i],before[j]);
   before[i]=before[j]=level;source+=level==1;second+=level==2;
   if(!i){
    if(d>=3){
     require(mark==-1,"extra contact");
     mark=d;delay=level;
     relative=countbits(anc[j]);
     size=countbits(support[j]);marks=countbits(support[j]&14);
    }
    continue;
   }
   int b=1+max(depth[i],depth[j]);
   if(b==1){
    src[i]=src[j]=++base;
    require(base<=6,"source count");
    hit[base]=(i<=3)+(j<=3);linked+=hit[base];
   }
   if(b==2){
    ++base2;
    require(depth[i]==1&&depth[j]==1,"L2 touches raw input");
    int a=src[i],c=src[j];
    int pol=kind[i],other=kind[j];
    require(pol==other&&a!=c,"L2 crosses signs");
    require((!peer[a]||peer[a]==c)&&(!peer[c]||peer[c]==a),"multiple partners");
    peer[a]=c;peer[c]=a;
    gates[a]|=1<<pol;gates[c]|=1<<pol;
   }
   depth[i]=depth[j]=b;kind[i]=0;kind[j]=1;
   support[i]=support[j]=support[i]|support[j];
   anc[i]=anc[j]=(anc[i]|anc[j])|(1<<d);
  }
  require(mark>=3&&linked<=1&&source==1+base-linked,"source stats");
  int diamonds=0,half=0;
  for(int i=1;i<=base;i++){
   if(gates[i]==3)diamonds++;
   if(gates[i]==1)half++;
   require(gates[i]!=2,"only upper comparison");
   if(hit[i])require(gates[i]==(base2==3?1:3),"marked input outside expected block");
  }
  require((diamonds==4&&half==0)||(diamonds==2&&half==2),"quartet structure");
  int shape=base==4&&base2==3&&linked==1?1:
            base==4&&base2==4&&linked==1?2:
            base==4&&base2==4&&linked==0?3:
            base==5&&base2==4&&linked==1?4:0;
  require(shape!=0,"head");
  ++tab[{shape,source,second,relative,size,marks,relative+3,size+4-marks,delay}];
 }
 require(fgetc(f)==EOF&&!ferror(f),"trailing data");fclose(f);
 cout<<"type,first,second,base_gates,base_inputs,marked_inputs,full_gates,full_inputs,contact_layer,classes\n";
 for(auto entry:tab){for(int v:entry.first)cout<<v<<',';cout<<entry.second<<'\n';}
}
