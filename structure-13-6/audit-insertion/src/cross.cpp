// Compute the complete marked count via Burnside, without orbit pruning.
// The 64-bit clang bundled with Lean has no system headers.
#ifdef NO_HEADERS
using W=unsigned long long;
struct FILE;
extern "C" {
 int printf(const char*,...);
 FILE* fopen(const char*,const char*);
 int fclose(FILE*);
 int fflush(FILE*);
 W fread(void*,W,W,FILE*);
 W fwrite(const void*,W,W,FILE*);
 int fseek(FILE*,long,int);
 int atoi(const char*);
 long clock();
 void exit(int);
}
#define CLOCKS_PER_SEC 1000
#else
#include <cstdio>
#include <cstdlib>
#include <ctime>
using W=unsigned long long;
#endif
using B=unsigned char;
static int id;
void error(int line){printf("invalid %d line %d\n",id,line);exit(3);}
#define check(cond) do {if(!(cond))error(__LINE__);} while(0)
constexpr int T=13;
W bit(int i){return W(1)<<i;}
struct Rows {W v[T];};
Rows all,val[64],bad[64],ok[64];
int pred[26][2],terminal[12],slot[12];
W forbid[64]; // ancestors including the vertex
int roots[6],nr,twin[64],lookup[65][65];
int image[64],col[64],endColor[64];
W fixedSets[720]; int group;
unsigned fromLow[64][4],anyLow[64];
W compatible[832];
void arrays(){
 int j=0;
 for(int x=0;x<4096;x++)if(__builtin_popcount(x)==5){
   // gcd(347,792)=1. Mix the order to expose failures earlier.
   int row=j*347%792;
   for(int a=0;a<12;a++)if(x>>a&1)val[a].v[row/64]|=bit(row%64);
   all.v[j/64]|=bit(j%64);
   j++;
 }
 check(j==792);
}
// Edge leaving a slot enters a base gate with another slot, or a terminal.
int other[64],go[2][64];
void graph(const B *g){
 for(int i=0;i<64;i++)other[i]=-1;
 nr=0;group=0;
 for(int j=0;j<64;j++){twin[j]=0;endColor[j]=-1;anyLow[j]=0;for(int h=0;h<4;h++)fromLow[j][h]=0;}
 for(int j=0;j<12;j++){
   slot[j]=j;forbid[j]=bit(j);fromLow[j][0]=1<<j;
 }
 for(int i=0;i<26;i++){
   int a=g[i]/16,b=g[i]%16;
   check(a<b && b<12);
   int p=slot[a],q=slot[b],y=12+2*i;
   pred[i][0]=p;pred[i][1]=q;
   other[p]=q;other[q]=p;
   for(int e=0;e<2;e++)go[e][p]=go[e][q]=y+e;
   if(p<12 && q<12){
     roots[nr]=i;twin[p]=twin[q]=1<<nr;nr++;
   }else{
     int u=p<12?64:p,v=q<12?64:q;
     lookup[u][v]=lookup[v][u]=1+i;
   }
   forbid[y]=forbid[p]|forbid[q]|bit(y);
   forbid[y+1]=forbid[p]|forbid[q]|bit(y+1);
   slot[a]=y;slot[b]=y+1;
   for(int h=1;h<4;h++)fromLow[y][h]=fromLow[p][h-1]|fromLow[q][h-1];
   for(int t=0;t<T;t++){
     val[y].v[t]=val[p].v[t]&val[q].v[t];
     val[y+1].v[t]=val[p].v[t]|val[q].v[t];
   }
 }
 for(int i=0;i<12;i++){terminal[i]=slot[i];endColor[slot[i]]=i/6;}
 for(int j=0;j<64;j++){
   col[j]=0;
   for(int h=0;h<4;h++)anyLow[j]|=fromLow[j][h];
   for(int t=0;t<T;t++)col[j]+=__builtin_popcountll(val[j].v[t]);
 }
}
// A non-root gate is identified by the unordered pair of predecessor slots,
// with 64 as placeholder for an unconsumed primary input. Every source
// permutation induces at most one gate map. Leaf flips are summed analytically.
int send[26];
void mappings(int r,int used){
 if(r<nr){
   int i=roots[r];
   for(int j=0;j<nr;j++)if(!(used>>j&1)){
     int y=roots[j];
     if(col[12+2*i]!=col[12+2*y])continue;
     send[i]=y;mappings(r+1,used|(1<<j));
   }
   return;
 }
 unsigned seen=0;W fixed=0;
 for(int i=0;i<26;i++){
   int p=pred[i][0],q=pred[i][1];
   int y;
   if(p<12 && q<12){
     y=send[i];
     image[p]=pred[y][0];image[q]=pred[y][1];
   }else{
     y=lookup[p<12?64:image[p]][q<12?64:image[q]]-1;
     if(y<0)return;
     if(p<12 || q<12){
       int a=pred[y][0],b=pred[y][1];
       image[p<12?p:q]=a<12?a:b;
     }
   }
   if(seen>>y&1)return;
   seen|=1<<y;
   image[12+2*i]=12+2*y;image[13+2*i]=13+2*y;
 }
 W allUsed=0;
 for(int i=0;i<64;i++){
   if(endColor[i]!=endColor[image[i]])return;
   allUsed|=bit(image[i]);if(image[i]==i)fixed|=bit(i);
 }
 check(allUsed==~W(0));
 fixedSets[group++]=fixed;
}
void clearLookup(){
 for(int i=0;i<26;i++){
   int u=pred[i][0],v=pred[i][1];
   if(u<12)u=64;
   if(v<12)v=64;
   lookup[u][v]=lookup[v][u]=0;
 }
}
// Clamp the slot to 1 in all 792 challenge rows, then simulate forwards.
// Rows on which it already was 1 can never end with six selected ones.
void forward(){
 Rows data[64];
 for(int j=0;j<12;j++)data[j]=val[j];
 for(int i=0;i<64;i++){
   int start=(i<12?0:1+(i-12)/2);
   for(int j=12;j<12+2*start;j++)data[j]=val[j];
   data[i]=all;
   for(int j=start;j<26;j++){
     int p=pred[j][0],q=pred[j][1];
     for(int t=0;t<T;t++){
        W a=data[p].v[t],b=data[q].v[t];
        data[12+2*j].v[t]=a&b;data[13+2*j].v[t]=a|b;
     }
   }
   for(int t=0;t<T;t++){
     W yes=all.v[t];
     for(int j=6;j<12;j++)yes&=data[terminal[j]].v[t];
     ok[i].v[t]=yes;bad[i].v[t]=all.v[t]&~(yes|val[i].v[t]);
   }
   if(i<12)data[i]=val[i];
 }
 // Convert each 8 x 8 tile by binary matrix transposition.
 for(int t=0;t<T;t++)for(int x=0;x<8;x++)for(int y=0;y<8;y++){
   W v=0;
   for(int j=0;j<8;j++)v|=((ok[y*8+j].v[t]>>(8*x))&255)<<(8*j);
   W u=(v^(v>>7))&0x00aa00aa00aa00aaULL; v^=u^(u<<7);
   u=(v^(v>>14))&0x0000cccc0000ccccULL; v^=u^(u<<14);
   u=(v^(v>>28))&0x00000000f0f0f0f0ULL; v^=u^(u<<28);
   for(int j=0;j<8;j++){
     W &word=compatible[64*t+8*x+j];
     word=(word>>8)|(((v>>(8*j))&255)<<56);
   }
 }
}
bool intersects(const Rows &a,const Rows &b){
 if(a.v[0]&b.v[0])return true;
 W v=0;for(int i=1;i<T;i++)v|=a.v[i]&b.v[i];return v!=0;
}
W total,rawTotal,multiTotal;
W mass,amb;
// Each cell holds twice the target count after Burnside weighting.
// Last two coordinates: low fresh triple, number of high-four start gates.
W local[14][14][2][5],global[14][14][2][5],marked[14][14],lm[14][14];
W totalCross,baseCross,rawCross,rawAmbCross;
void classify(int a,int b,int c,int d,W z,unsigned weight,bool more){
 int contact[]={a,b,c,d};
 int count[2]={},hs=0;bool star=false;
 for(int e=0;e<2;e++){
   for(int x=0;x<13;x++){
     int u=x==12?a:x;
     int depth=0,opening=0;
     bool fresh=true;
     bool sameStart=false;
     for(;;){
       if(z&bit(u)){
          // The extra comparison at u is visited before its base consumer.
          bool first=(u==a);
          bool freshMate=(x==12&&depth==0)?u<12:first;
          if(depth==0 && first && x==12 && u<12)sameStart=true;
          if(fresh&&freshMate)opening++;else fresh=false;
          depth++;
          if(!e){
             int j=0;while(contact[j]!=u)j++;
             depth+=3-j;
             for(j++;j<4&&fresh;j++){
                if(contact[j]<12)opening++;else fresh=false;
             }
             break;
          }
       }
       int mate=other[u];
       if(mate<0)break;
       bool freshMate=mate<12&&!(z&bit(mate));
       if(depth==0 && freshMate && x>mate)sameStart=true;
       if(fresh&&freshMate)opening++;else fresh=false;
       depth++;
       u=go[e][u];
     }
     check(depth<=4 && depth>0);
     if(depth==4){
       count[e]++;
       if(e&&!sameStart)hs++;
     }
     if(opening>=3){
       check(depth==4 && !e);
       star=true;
     }
   }
 }
 int l=count[0],h=count[1];
 check(l>=1 && l<=3 && (l==3)==more);
 check(h<=4 && hs<=h && (h==0)==(hs==0));
 check(star==(a<12&&b<12&&c<12));
 local[l][h][star][hs]+=W(weight)*(more?1:2);
 lm[l][h]+=weight;
 if(h){rawCross++;if(more)rawAmbCross++;}
}
void hit(int a,int b,int c,int d){
 W z=bit(a)|bit(b)|bit(c)|bit(d);
 int stab=0;
 for(int j=0;j<group;j++)stab+=!(z&~fixedSets[j]);
 check(stab>0);
 int t=twin[a]|twin[b]|twin[c]|twin[d];
 unsigned weight=unsigned(stab)<<(nr-__builtin_popcount(t));
 mass+=weight;rawTotal++;
 // An additional low four-path meets one of contacts 2,3,4 first.
 unsigned exclude=anyLow[a];
 bool more=fromLow[b][1]&~exclude;
 exclude|=anyLow[b];more|=bool(fromLow[c][2]&~exclude);
 exclude|=anyLow[c];more|=bool(fromLow[d][3]&~exclude);
 classify(a,b,c,d,z,weight,more);
 if(more){
   amb+=weight;
   // Test the local shape for every raw ambiguous record before quotienting.
   check(b>=12 && b%2==0);
   int j=(b-12)/2;
   int u=pred[j][0],v=pred[j][1];
   check(u<12 && v<12 && (a==u || a==v || a==b+1));
 }
}
unsigned search(){
 mass=amb=0;
 W first=0;
 for(int i=0;i<64;i++)if(!intersects(bad[i],all))first|=bit(i);
 for(int i=0;i<64;i++)for(int j=i+1;j<64;j++){
   bool ij=(first&bit(i))&&!(forbid[i]&bit(j))&&!intersects(val[i],bad[j]);
   bool ji=(first&bit(j))&&!(forbid[j]&bit(i))&&!intersects(val[j],bad[i]);
   if(!ij&&!ji)continue;
   Rows need;
   for(int t=0;t<T;t++)need.v[t]=val[i].v[t]&val[j].v[t];
   W avail=~(forbid[i]|forbid[j]);
   for(W w=avail;w;w&=w-1){
     int c=__builtin_ctzll(w);
     if(intersects(need,bad[c]))continue;
     W allowed=avail&~forbid[c];
     bool pending=false;
     for(int t=0;t<T && allowed;t++){
       W active=need.v[t]&val[c].v[t];
       pending|=bool(active);
       while(active&&allowed){
          allowed&=compatible[64*t+__builtin_ctzll(active)];
          active&=active-1;
       }
     }
     if(!pending)continue;
     while(allowed){
       int d=__builtin_ctzll(allowed);
       if(ij)hit(i,j,c,d);
       if(ji)hit(j,i,c,d);
       allowed&=allowed-1;
     }
   }
 }
 int denom=group<<nr;
 check(denom && !(mass%denom) && !(amb%denom) && !((amb/denom)%2));
 baseCross=0;
 W sum=0,sm=0;
 for(int l=1;l<=3;l++)for(int h=0;h<=4;h++){
   check(lm[l][h]%denom==0);
   marked[l][h]+=lm[l][h]/denom;sm+=lm[l][h]/denom;
   lm[l][h]=0;
   for(int r=0;r<=1;r++)for(int p=0;p<=4;p++){
     W &v=local[l][h][r][p];
     check(v%(2*denom)==0);
     W count=v/(2*denom);
     global[l][h][r][p]+=count;v=0;
     sum+=count;if(h)baseCross+=count;
   }
 }
 check(sm==mass/denom && sum==(mass-amb/2)/denom);
 totalCross+=baseCross;
 multiTotal+=amb/denom;
 return mass/denom;
}
int main(int argc,char**argv){
 if(argc!=9)return 4;
 FILE*inter=fopen(argv[8],"wb");check(inter);
 FILE*cat=fopen(argv[1],"rb"),*out=fopen(argv[2],"wb");
 FILE*plain=fopen(argv[7],"wb");
 check(plain);
 int first=atoi(argv[3]),last=atoi(argv[4]),secs=atoi(argv[5]),progress=atoi(argv[6]);
 check(cat&&out&&0<=first&&first<last&&last<=574968&&secs>0&&progress>0);
 check(fseek(cat,26L*first,0)==0);
 arrays();long t0=clock();int support=0;
 for(id=first;id<last;id++){
   B g[26];check(fread(g,1,26,cat)==26);
   graph(g);mappings(0,0);clearLookup();forward();
   unsigned z=search();total+=z;support+=z>0;
   B rec[4]={B(z),B(z>>8),B(z>>16),B(z>>24)};
   check(fwrite(rec,1,4,out)==4);
   z-=unsigned(amb/(group<<nr)/2);
   B rec2[4]={B(z),B(z>>8),B(z>>16),B(z>>24)};
   check(fwrite(rec2,1,4,plain)==4);
   W v=baseCross;
   B rec3[4]={B(v),B(v>>8),B(v>>16),B(v>>24)};
   check(fwrite(rec3,1,4,inter)==4);
   if((id+1-first)%progress==0 || id==last-1){
     double t=double(clock()-t0)/CLOCKS_PER_SEC;
     printf("%d..%d marked=%llu raw=%llu multi=%llu support=%d cross=%llu time=%.3f\n",first,id+1,total,rawTotal,multiTotal,support,totalCross,t);
     fflush(nullptr);
     if(t>secs)return 2;
   }
 }
 check(fclose(out)==0 && fclose(plain)==0);fclose(cat);
 check(fclose(inter)==0);
 printf("rawCross=%llu rawAmbCross=%llu unmarkedCross=%llu\n",rawCross,rawAmbCross,totalCross);
 for(int l=1;l<=3;l++)for(int h=0;h<=4;h++){
   printf("marked %d %d %llu\n",l,h,marked[l][h]);
   for(int r=0;r<=1;r++)for(int p=0;p<=4;p++){
      W v=global[l][h][r][p];
      if(v)printf("cell %d %d %d %d %llu\n",l,h,r,p,v);
   }
 }
 printf("COMPLETE\n");return 0;
}

