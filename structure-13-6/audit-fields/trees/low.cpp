// Exhaust all packed low chains. Independently propagate provenance and test the weight-six layer.
#include <array>
#include <cassert>
#include <map>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint64_t;
using Row=array<U,27>;
using Net=array<unsigned char,30>;
using Key=array<int,5>;
Row start[13];int qty=0;

int scan(const Net& g,bool tree,Key& cell){
    int set[2][13]={},len[2][13]={},level[13]={},port[13]={},source=0;
    bool pure[13],can[13];Row val[13];
    int gate[2][6]={};int leaves=0;
    for(int i=0;i<13;i++){
        set[0][i]=set[1][i]=1<<i;
        pure[i]=can[i]=true;val[i]=start[i];
    }
    for(int t=0;t<30;t++){
        int a=g[t]>>4,b=g[t]&15;assert(a<b&&b<13);
        int h=1+max(level[a],level[b]);
        if(h==1){
            port[a]=2*source+1;port[b]=2*source+2;source++;
        }else if(h==2&&tree){
            int x=port[a],y=port[b];if(x>y)swap(x,y);
            if(!x){assert(y==2||y==4);leaves++;}
            else{
                assert((x%2)==(y%2));int polarity=1-x%2;
                int i=(x-1)/2,j=(y-1)/2;
                assert(i<j&&!gate[polarity][i]&&!gate[polarity][j]);
                gate[polarity][i]=1+j;gate[polarity][j]=1+i;
            }
        }
        level[a]=level[b]=h;
        for(int d=0;d<2;d++){
            for(int side=0;side<2;side++){
                int q=side?b:a,opp=side?a:b;
                for(int mask=set[d][q];mask;mask&=mask-1){
                    int i=__builtin_ctz(mask);++len[d][i];
                    if(d==1&&len[d][i]<=3)can[i]&=pure[opp];
                }
            }
            set[d][d?b:a]=set[d][a]|set[d][b];set[d][d?a:b]=0;
        }
        pure[a]&=pure[b];pure[b]=false;
        for(int r=0;r<27;r++){
            U p=val[a][r],q=val[b][r];
            val[a][r]=p&q;val[b][r]=p|q;
        }
    }
    int ones=0,L=0,H=0;
    for(int i=0;i<13;i++){
        bool bit=val[i][0]&1;
        for(int j=0;j<27;j++)assert(val[i][j]==(bit?(j==26?(U(1)<<52)-1:~U(0)):0));
        ones+=bit;
        assert(len[0][i]<=4&&len[1][i]<=4);
        if(len[0][i]==4)L|=1<<i;
        if(len[1][i]==4){H|=1<<i;assert(!can[i]);}
    }
    assert(ones==6&&L==(tree?0:3));
    if(tree){
        assert(gate[0][0]==2&&gate[0][1]==1&&!gate[1][0]&&!gate[1][1]);
        int D=0;
        for(int i=2;i<source;i++){
            assert(gate[0][i]==gate[1][i]);
            D+=gate[0][i]>i+1;
        }
        assert(source==5||source==6);assert(D==1||D==2);
        cell[0]=source;cell[2]=H;cell[3]=D;cell[4]=leaves;
    }
    return H;
}
int main(){
    for(int row=0;row<8192;row++)if(__builtin_popcount(row)==6){
        for(int i=0;i<13;i++)if((row>>i)&1)start[i][qty/64]|=U(1)<<(qty%64);
        ++qty;
    }
    assert(qty==1716&&qty%64==52);
    FILE* f=fopen("../../classes/run/star.bin","rb");assert(f);
    map<Key,int> count;
    for(int i=0;i<1227264;i++){
        Net g;assert(fread(g.data(),1,30,f)==30&&g[0]==1&&g[1]==2&&g[2]==3);
        Key key{};key[1]=scan(g,false,key);
        g[1]=0x23;g[2]=0x02;
        scan(g,true,key);
        count[key]++;
    }
    assert(fgetc(f)==EOF);fclose(f);
    for(const auto& row:count){
        printf("row");for(int i:row.first)printf(" %d",i);printf(" %d\n",row.second);
    }
    printf("complete 1227264\n");
}

