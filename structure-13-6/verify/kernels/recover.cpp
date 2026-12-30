// L1 tree recovery following classes/recover.cpp, using packed full images,
// explicit column permutations and compact separate chaining for n<=11.
#include "common.hpp"
U salt[R+1];
struct Item{
    U bits[15],next;
    B order[N],depth;
};
vector<Item> entries;
vector<U> bucket;
U form(const Mat&x,int d,Item&r){
    U extra[N]={};bool tie=false;
    for(int i=0;i<n;++i){
        r.order[i]=B(i);
        if(x.c[i]&&x.c[i]<x.size)
            for(int j=0;j<i;++j)if(x.c[j]==x.c[i])tie=true;
    }
    if(tie)for(int i=0;i<x.size;++i){
        U s=0;for(int v=x.v[i];v;v&=v-1)s+=salt[x.c[__builtin_ctz(v)]];
        s=mix(s);
        for(int v=x.v[i];v;v&=v-1)extra[__builtin_ctz(v)]+=s;
    }
    sort(r.order,r.order+n,[&](int i,int j){
        if(x.c[i]!=x.c[j])return x.c[i]<x.c[j];
        if(extra[i]!=extra[j])return extra[i]<extra[j];
        return i<j;
    });
    int h[N];for(int i=0;i<n;++i)h[r.order[i]]=1<<i;
    for(int j=0;j<x.size;++j){
        int a=0;for(int v=x.v[j];v;v&=v-1)a+=h[__builtin_ctz(v)];
        int b=code[a];r.bits[b>>5]|=1u<<(b&31);
    }
    r.depth=B(d);
    U t=d;for(int j=0;j<words;j++)t=(t+r.bits[j])*0x9e3779b9u;
    return mix(t)&(bucket.size()-1);
}
int find(U j,const Item&key){
    for(U a=bucket[j];a;a=entries[a-1].next){
        const Item&r=entries[a-1];
        if(r.depth==key.depth&&!memcmp(r.bits,key.bits,words*4))return int(a)-1;
    }
    return -1;
}
void install(const Mat&x,int d){
    need(entries.size()<entries.capacity(),"live cap");
    x.profile(d,true);
    Item key={};U j=form(x,d,key);
    need(find(j,key)<0,"duplicate live");
    key.next=bucket[j];bucket[j]=++live;entries.push_back(key);
    U raw[15]={};
    for(int j=0;j<x.size;++j){int b=code[x.v[j]];raw[b>>5]|=1u<<(b&31);}
    fputc(d,side);need(fwrite(raw,4,words,side)==size_t(words),"witness write");
}
void parse(FILE*f,const Mat&x,int d){
    need(d<m,"level");treeNodes++;
    if(treeNodes%16384==0)bound();
    bool present[2048]={};x.mark(present);
    for(;;){
        int b=fgetc(f);
        if(b==0||b==255){if(b)install(x,d);return;}
        int i=b>>4,j=b&15;
        need(b>0&&i<j&&j<n,"tree edge");
        Mat y;x.step(y,i,j,present);parse(f,y,d+1);
    }
}
void send(int u){
    const auto&r=entries[u];
    Mat x={};
    for(int j=0;j<words;j++)for(U v=r.bits[j];v;v&=v-1){
        int w=masks[(j<<5)+__builtin_ctz(v)],z=0;
        while(w){int a=r.order[__builtin_ctz(w)];w&=w-1;z|=1<<a;x.c[a]++;}
        x.v[x.size++]=S(z);
    }
    bool present[2048]={};x.mark(present);
    Edge e[55];int count=0;
    for(int i=0;i<n;i++)if(x.c[i]&&x.c[i]!=x.size)
    for(int j=i+1;j<n;j++)if(x.c[j]&&x.c[j]!=x.size){
        steps++;
        int mask=(1<<i)|(1<<j),needBit=1<<(x.c[i]<=x.c[j]?i:j);
        bool useful=false;
        for(int t=0;t<x.size;t++)if((x.v[t]&mask)==needBit){useful=true;break;}
        if(!useful)continue;
        attempts++;
        Mat y;x.step(y,i,j,present);
        if(!y.profile(r.depth+1,false)){skips++;continue;}
        Item key={};
        U h=form(y,r.depth+1,key);
        int v=find(h,key);
        if(v<0)continue;
        need(v<u,"graph order");
        Edge&a=e[count++];a.a=B(i);a.b=B(j);a.child=v;
        for(int l=0;l<n;l++)a.p[key.order[l]]=entries[v].order[l];
    }
    need(count>0,"dead live node");
    emit(u,e,count);
}
int main(int argc,char**argv){
    if(argc!=4){fprintf(stderr,"usage: recover TREE OUTPUT_STEM SECONDS\n");return 2;}
    started=clock();limit=2000000;seconds=atoi(argv[3]);
    need(seconds>0&&seconds<20000,"time cap");
    FILE*f=fopen(argv[1],"rb");need(f,"tree");
    for(int c:{84,49,52,1})need(fgetc(f)==c,"header");
    n=fgetc(f);k=fgetc(f);m=fgetc(f);
    need((n==10||n==11)&&(k==4||k==5)&&m==3*n-10,"task");
    expected=n==10?(k==4?54968:28151):(k==4?808237:66145);
    int expectedLive=n==10?(k==4?81228:34581):(k==4?1606547:76517);
    cells=1;while(cells<U(expected*2))cells*=2;
    table.resize(cells);entries.reserve(expectedLive);
    bucket.resize(expectedLive>100000?4194304:262144);
    Mat x={};
    for(int j=0;j<1<<n;j++)if(__builtin_popcount(j)==k){
        code[j]=x.size;masks[x.size]=j;x.v[x.size++]=S(j);
        for(int w=j;w;w&=w-1)++x.c[__builtin_ctz(w)];
    }
    rows=x.size;words=(rows+31)/32;
    for(int j=0;j<=R;j++)salt[j]=mix(173+j);
    string stem=argv[2];
    graph=fopen((stem+".graph").c_str(),"wb");side=fopen((stem+".images").c_str(),"wb");
    need(graph&&side,"output");
    Mat y={};y.size=1;y.v[0]=x.v[x.size-1];for(int i=n-k;i<n;i++)y.c[i]=1;
    install(y,m);parse(f,x,0);
    need(fgetc(f)==EOF&&feof(f)&&!ferror(f)&&!fclose(f),"end");
    need(live==expectedLive&&profileCount==expected&&entries.back().depth==0,"totals");
    printf("n=%d k=%d m=%d records=%d live=%d profiles=%d seconds=%.3f\n",n,k,m,treeNodes,live,profileCount,double(clock()-started)/CLOCKS_PER_SEC);fflush(stdout);
    fprintf(graph,"%d %d %d %d\n",n,k,m,live-1);
    for(int i=1;i<live;i++){
        nodes++;send(i);
        if(nodes%4096==0)bound();
        if(nodes%100000==0){
            printf("progress nodes=%d edges=%d seconds=%.3f\n",nodes,arcCount,double(clock()-started)/CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }
    bound();need(!ferror(graph)&&!ferror(side)&&!fclose(graph)&&!fclose(side),"write files");
    printf("COMPLETE nodes=%d edges=%d active=%d useful=%d miss=%d seconds=%.3f\n",live,arcCount,steps,attempts,skips,double(clock()-started)/CLOCKS_PER_SEC);
}
