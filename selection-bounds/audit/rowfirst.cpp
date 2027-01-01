// A row-first enumeration of all seven potential failures modulo the marked
// source-pair roles, with no choice of a distinguished initial triple.
#include <iostream>
#include <map>
#include <array>
#include <algorithm>
#include <vector>
#include <cassert>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
int pc(int a){return __builtin_popcount(a);}
using Key=array<int,10>;
int m,w,matched[14],patterns;
long long calls=0;
map<Key,int> orbit[5];
void input(){
    for(int id=1;id<=13;id++){
        cin>>m;assert(m==3||m==4);
        int row[7];for(int&x:row){cin>>x;assert(cin&&pc(x)==7&&x<8192);}
        int p[7]={0,1,2,3,4,5,6};
        do{
            Key a{};
            for(int j=0;j<7;j++){
                int r=8191^row[p[j]];
                for(int t=0;t<m;t++){
                    int pair=(r>>(2*t))&3;assert(pair==0||pair==3);
                    if(pair)a[t]|=1<<j;
                }
                for(int t=2*m;t<13;t++)if(r>>t&1)a[t-m]|=1<<j;
            }
            sort(a.begin(),a.begin()+m);sort(a.begin()+m,a.begin()+13-m);
            auto &entry=orbit[m][a];assert(!entry||entry==id);entry=id;
        }while(next_permutation(p,p+7));
    }
    int z;assert(!(cin>>z));
}
// row masks of the source-pair incidence followed by free positions
int rows[7],fixedBits[7];
void fillRows(int j,Key a){
    ++calls;
    if(j==7){
        for(int i=0;i<13-m;i++)for(int t=0;t<i;t++)if(!(a[i]&a[t]))return;
        sort(a.begin(),a.begin()+m);sort(a.begin()+m,a.begin()+13-m);
        int which=orbit[m].at(a);
        ++matched[which];return;
    }
    int need=6-2*pc(fixedBits[j]);
    // Order free columns by their row prefixes, keeping a single ordering
    // within each current group of indistinguishable columns.
    int equal=0,must=0;
    for(int i=0;i<w;i++){
        if(i && a[m+i]==a[m+i-1])equal|=1<<i;
        if(pc(a[m+i])+6-j<3)must|=1<<i;
    }
    for(int r=0;r<(1<<w);r++){
        if(pc(r)!=need||(r&must)!=must||((r<<1)&~r&equal))continue;
        int whole=fixedBits[j]|(r<<m);
        bool ok=true;
        for(int t=0;t<j;t++)if(whole==rows[t])ok=false;
        if(!ok)continue;
        Key b=a;
        for(int t=0;t<m+w;t++)if(whole>>t&1)b[t]|=1<<j;
        // Every old source column whose support is exhausted must
        // already have a common row with every free column.
        for(int t=0;t<m;t++){
            bool exhausted=true;
            for(int u=j+1;u<7;u++)if(fixedBits[u]>>t&1)exhausted=false;
            if(exhausted)for(int i=m;i<m+w;i++)if(!(b[t]&b[i]))ok=false;
        }
        if(ok){rows[j]=whole;fillRows(j+1,b);}
    }
}
// Every pair of sources meets in exactly one row. Thus the nontrivial rows
// partition the edges of K_m into cliques of size 2 or 3.
void cliques(int start,int d,int remaining){
    if(!remaining){
        for(int extra=0;extra<=1;extra++){
            int h=d;
            for(int i=0;i<m;i++){
                int quota=3+(extra&&i==0);
                for(int j=0;j<d;j++)quota-=(fixedBits[j]>>i)&1;
                assert(quota>=0);
                while(quota--){if(h<7)fixedBits[h]=1<<i;++h;}
            }
            if(h>7)continue;
            while(h<7)fixedBits[h++]=0;
            ++patterns;fillRows(0,{});
        }
        return;
    }
    for(int a=start;a<(1<<m);a++)if(pc(a)==2||pc(a)==3){
        int edges=0;
        for(int i=0;i<m;i++)if(a>>i&1)for(int j=0;j<i;j++)if(a>>j&1)edges|=1<<(i*m+j);
        if((remaining&edges)!=edges)continue;
        // K4 has only six edges, each item accounts for at least one.
        assert(d>=0 && d<6);
        fixedBits[d]=a;cliques(a+1,d+1,remaining^edges);
    }
}
int main(){
    input();
    for(m=3;m<=4;m++){
        w=13-2*m;int mask=0;
        for(int i=0;i<m;i++)for(int j=0;j<i;j++)mask|=1<<(i*m+j);
        cliques(0,0,mask);
    }
    cout<<"source incidence patterns "<<patterns<<" partial states "<<calls<<endl;
    for(int i=1;i<=13;i++){cout<<i<<" matches "<<matched[i]<<endl;assert(matched[i]);}
}
