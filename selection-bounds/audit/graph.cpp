// Independent positive-graph check, directed pair colors and orbit search.
// Run with assertions enabled, GCC.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <numeric>
#include <cstdint>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
constexpr int n=13, root=219430;
using P=array<uint8_t,n>;
using U=uint64_t;
using I=int64_t;
I plus_checked(I x,I y){I z;assert(!__builtin_add_overflow(x,y,&z));return z;}
I times_checked(I x,I y){I z;assert(!__builtin_mul_overflow(x,y,&z));return z;}
P id;
struct Edge{int to,i,j;P name;};
vector<Edge> e[root+1];
int rem[root+1];
vector<uint16_t> rows[root+1];
constexpr I base=1000000000;
I paths[root+1],high[root+1];
ostream& number(I v){
    if(v>=10)number(v/10);
    return cout<<int(v%10);
}
const Edge* lookup(int u,int i,int j){
    for(auto &a:e[u])if((a.i==i&&a.j==j)||(a.j==i&&a.i==j))return &a;
    return nullptr;
}
struct Cursor{
    int u;
    P p;
    bool step(int i,int j){
        auto a=lookup(u,p[i],p[j]); if(!a)return false;
        if(p[i]>p[j])swap(p[i],p[j]);
        for(auto &k:p)k=a->name[k];
        u=a->to;return true;
    }
    bool sorter(int x,int t){
        return step(x,x+1)&&(t?step(x+1,x+2)&&step(x,x+1):step(x,x+2)&&step(x+1,x+2));
    }
};
uint16_t mapped(int x,const P &p){
    int y=0;
    for(int k=x;k;k&=k-1)y|=1<<p[__builtin_ctz(k)];
    return y;
}
void validate(){
    int i,j,t,u,v;
    cin>>i>>j>>t>>u;assert(i==13&&j==6&&t==27&&u==root);
    int count=0;
    while(cin>>u>>v>>i>>j){
        assert(0<=v&&v<u&&u<=root&&0<=i&&i<j&&j<n&&!lookup(u,i,j));
        P p;
        for(auto &b:p){cin>>t;assert(cin&&0<=t&&t<n);b=t;}
        assert(mapped(8191,p)==8191);
        e[u].push_back({v,i,j,p});++count;
    }
    assert(cin.eof()&&count==1028027);
    for(int x=0;x<8192;x++)if(__builtin_popcount(x)==6){
        int a=__builtin_popcount(x&7);
        rows[root].push_back((x&~7)|((8-(8>>a))&7));
    }
    auto clean=[](auto &z){sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());};
    clean(rows[root]);assert(rows[root].size()==792);rem[root]=27;
    U checked=0,squares=0;
    for(u=root;u>=0;u--){
        assert(!rows[u].empty()&&(rows[u].size()==1)==(!u)&&(!rem[u])==(!u)&&e[u].empty()==(!u));
        for(auto &a:e[u]){
            vector<uint16_t> next;P inverse;
            for(int k=0;k<n;k++)inverse[a.name[k]]=k;
            int A=1<<a.name[a.i],B=1<<a.name[a.j],mask=0;
            for(int x:rows[u]){
                int y=mapped(x,a.name);
                mask|=1<<((!!(y&A))+2*!!(y&B));
                if((y&A)&&!(y&B))y+=B-A;
                next.push_back(y);++checked;
            }
            assert((mask&6)==6);clean(next);
            if(rows[a.to].empty()){rows[a.to]=next;rem[a.to]=rem[u]-1;}
            assert(rows[a.to]==next&&rem[a.to]==rem[u]-1);
            for(auto &b:e[a.to]){
                i=inverse[b.i]; j=inverse[b.j];
                if(i==a.i||i==a.j||j==a.i||j==a.j)continue;
                ++squares;
                Cursor c{u,id};
                assert(c.step(i,j)&&c.step(a.i,a.j));
                // Edgewise equality implies conjugate physical images.
            }
        }
    }
    paths[0]=1;
    for(u=1;u<=root;u++)for(auto &a:e[u]){
        paths[u]+=paths[a.to];
        high[u]=plus_checked(high[u],plus_checked(high[a.to],paths[u]/base));
        paths[u]%=base;
    }
    cout<<"vertices "<<root+1<<" edges "<<count<<" row checks "<<checked<<" squares "<<squares<<" paths ";
    assert(high[root]==14179831433170LL&&paths[root]==387815600);
    number(high[root]);number(paths[root])<<endl;
}
// Refinement on directed pairs using weighted common neighbors.
U f(U a){
    a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL;
    return a^(a>>31);
}
struct Color{
    U w[n][n]={},total;
    Color(int u){
        for(int x:rows[u])for(int a=x;a;a&=a-1)for(int b=x;b;b&=b-1)
            ++w[__builtin_ctz(a)][__builtin_ctz(b)];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(i!=j)w[i][j]+=2048*(w[i][i]+2048*w[j][j]);
        for(int t=0;t<2;t++){
            U m[n][n]={};
            for(int i=0;i<n;i++)for(int j=0;j<n;j++){
                m[i][j]=f(w[i][j]);
                for(int k=0;k<n;k++)m[i][j]+=f(w[i][k]+10000000019ULL*w[k][j]);
            }
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)w[i][j]=f(m[i][j]);
        }
        total=f(rem[u]+128*rows[u].size());
        for(auto &a:w)for(U x:a)total+=x;
    }
    U key(int i,int j)const{return f(total*3+w[i][j]+w[j][i]);}
};
// If colors tie, try every color-compatible bijection, marking the pair
// as a set. Verify the actual mapped image at each surviving leaf.
bool same(int u,int i,int j,const Color &a,int v,int x,int y){
    if(rem[u]!=rem[v]||rows[u].size()!=rows[v].size())return false;
    Color b(v);P p{};
    int mask=(1<<i)|(1<<j),target=(1<<x)|(1<<y);
    auto find=[&](auto &self,int h,int used)->bool{
        if(h==n){
            for(int z:rows[u])if(!binary_search(rows[v].begin(),rows[v].end(),mapped(z,p)))return false;
            return true;
        }
        for(int k=0;k<n;k++){
            if((used>>k&1)||((mask>>h&1)!=(target>>k&1))||a.w[h][h]!=b.w[k][k])continue;
            int t=0;while(t<h&&a.w[h][t]==b.w[k][p[t]])++t;
            if(t<h)continue;
            p[h]=k;if(self(self,h+1,used|(1<<k)))return true;
        }
        return false;
    };
    return find(find,0,0);
}
void closure(){
    using Record=pair<U,int>;
    vector<Record> positive; positive.reserve(1028027);
    for(int u=1;u<=root;u++){
        Color s(u);for(auto &a:e[u])positive.emplace_back(s.key(a.i,a.j),256*u+16*a.i+a.j);
    }
    sort(positive.begin(),positive.end());
    U absent=0,ambiguous=0,tested=0;
    for(int u=0;u<=root;u++){
        Color s(u);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!lookup(u,i,j)){
            ++absent;
            U k=s.key(i,j);
            auto pos=lower_bound(positive.begin(),positive.end(),Record{k,0});
            for(;pos!=positive.end()&&pos->first==k;++pos){
                int z=pos->second;++tested;
                if(same(u,i,j,s,z/256,z/16%16,z%16))++ambiguous;
            }
        }
    }
    cout<<"omitted "<<absent<<" candidates "<<tested<<" isomorphic "<<ambiguous<<endl;
    assert(!ambiguous);
}
#include "orbit.inc"
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    iota(id.begin(),id.end(),0);
    validate();closure();classes();
}
