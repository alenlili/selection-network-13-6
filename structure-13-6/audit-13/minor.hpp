// A false result proves impossibility for a free target in r comparisons.
// True means only "not discharged". Variables retain their original indices
// until the last mandatory restriction. Thereafter an <=8-bit truth table suffices.
namespace Minor {
using Bits=array<U,8>;
struct Record { Bits key; int budget; }; // positive: proved impossible up to budget
static Record cache[1<<20];
static long long trials,miss,rankdrops;
bool enough(const uint16_t *x,int m,int r){
    if(m<=r+1 || r>=12)return true;
    int base[13]={};
    for(int i=1;i<m;++i){
        int w=x[0]^x[i];
        while(w){
            int k=31-__builtin_clz(w);
            if(!base[k]){
                if(--r<0){++rankdrops;return false;}
                base[k]=w;break;
            }
            w^=base[k];
        }
    }
    return true;
}
struct Option { int score; U left,right; };
bool check(const uint16_t *x,int m,int r,bool mandatory=false){
    if(m==1)return true;
    if(r<1 || m>(1<<r))return false;
    int c[13]={};
    for(int j=0;j<m;++j)for(U w=x[j];w;)++c[take(w)];
    int col[13],q=0,best=-1;
    for(int i=0;i<13;++i)if(c[i]>0&&c[i]<m){
        if(best<0||abs(2*c[i]-m)>abs(2*c[best]-m))best=i;
        int j=q++;
        while(j>0&&c[col[j-1]]>c[i]){col[j]=col[j-1];--j;}
        col[j]=i;
    }
    if(!mandatory){
        if(q>r+1&&!enough(x,m,r))return false;
        if(q<=3||r>=2*q-1)return true;
    }
    if(mandatory||q>8){
        uint16_t rest[1716];int n=0;
        for(int i=0;i<m;++i)if(int(x[i]>>best&1)==(2*c[best]>m))rest[n++]=x[i];
        return check(rest,n,r-1);
    }
    ++trials;
    U map[13]={};
    for(int i=0;i<q;++i)map[col[i]]=1u<<i;
    Bits truth={};
    uint16_t rows[256];
    for(int i=0;i<m;++i){
        int z=0;
        for(U w=x[i];w;)z|=map[take(w)];
        truth[z/32]|=1u<<(z%32);rows[i]=z;
    }
    U h=0;
    for(U w:truth)h=(h*2654435761u)^w;
    h^=h>>16; h*=0x27d4eb2du;h^=h>>15;
    Record &entry=cache[h% (1<<20)];
    if(entry.key==truth){
        if(entry.budget>=r)return false;
        if(entry.budget<0 && -entry.budget<=r)return true;
    }
    ++miss;
    // At this point the key is the ENTIRE projected, relabeled image.
    bool maybe=false;
    if(q<=5||check(x,m,r,true)){
        Option op[28];int count=0;
        for(int i=0;i<q;++i)for(int j=i+1;j<q;++j){
            U a=1u<<i,b=1u<<j;
            int moved=0;
            for(int l=0;l<m;++l)moved+=((rows[l]&(a|b))==a);
            // c[i]<=c[j] implies the reverse pattern occurs whenever this one does.
            if(moved)op[count++]={moved,a,b};
        }
        sort(op,op+count,[](Option a,Option b){return a.score>b.score;});
        for(int i=0;i<count&&!maybe;++i){
            U a=op[i].left,b=op[i].right;
            uint16_t child[256]; int n=0;
            for(int l=0;l<m;++l){
                int w=rows[l];
                if((w&(a|b))==a){
                    w^=a|b;
                    if(truth[w/32]>>(w%32)&1)continue;
                }
                child[n++]=w;
            }
            maybe=check(child,n,r-1);
        }
    }
    entry={truth,maybe?-r:r};
    return maybe;
}
}
