// Marked low-star classification. C++14, no dependencies beyond the
// checked 12-wire graph. Cases are defined by the two earliest layers
// and three marked base inputs. A cached value depends only on the graph
// vertex, the active frontier, the phase and the sorted extra rows.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <set>
#include <map>

#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=unsigned;
using S=uint16_t;
constexpr int N=12, FULL=4095, SIZE=2255, ROOT=2254;
void check(bool ok,const char*why){if(!ok){cerr<<why<<"\n";exit(2);}}
int bit(U x){return __builtin_ctz(x);}
int bits(U x){return __builtin_popcount(x);}
int ce(int z,int i,int j){int a=1<<i,b=1<<j;return ((z&(a|b))==a)?z^(a|b):z;}
using Perm=array<int,N>;
const Perm ID={0,1,2,3,4,5,6,7,8,9,10,11};
int move_bits(int z,const Perm&p){
 int w=0;
 for(;z;z&=z-1)w|=1<<p[bit(z)];
 return w;
}
struct Edge {
 int child,i,j,pairmask;
 Perm p;
 S low[64],high[64];
 int mv(int z)const{return low[z&63]|high[z>>6];}
 int gate(int z)const{return mv(ce(z,i,j));}
};
struct Vertex {
 int depth=-1,ones=0,zeros=0;
 vector<Edge> g;
 bitset<4096> ordinary;
} V[SIZE];
void read_graph(const char*path){
 ifstream in(path);int n,k,m,r,u;
 check(bool(in>>n>>k>>m>>r)&&n==12&&k==6&&m==26&&r==ROOT,"graph header");
 int ne=0;
 while(in>>u){
  Edge e;check(bool(in>>e.child>>e.i>>e.j)&&0<=e.child&&e.child<u&&u<SIZE&&0<=e.i&&e.i<e.j&&e.j<N,"bad edge");
  e.pairmask=(1<<e.i)|(1<<e.j);
  for(int&t:e.p)check(bool(in>>t)&&t>=0&&t<N,"map range");
  check(move_bits(FULL,e.p)==FULL,"map is not bijective");
  for(int z=0;z<64;z++){e.low[z]=move_bits(z,e.p);e.high[z]=move_bits(z<<6,e.p);}
  V[u].g.push_back(e);ne++;
 }
 check(ne==10329&&in.eof(),"edge count");
 V[r].depth=0;
 for(int t=0;t<4096;t++)if(bits(t)==6)V[r].ordinary[t]=1;
 for(u=r;u>=0;u--){
  auto&z=V[u];
  check(z.depth>=0&&z.ordinary.any()&&(z.g.empty()==(u==0)),"reachability");
  z.ones=z.zeros=FULL;
  for(int x=0;x<=FULL;x++)if(z.ordinary[x]){
   z.ones&=x;z.zeros&=~x;
  }
  for(auto&e:z.g){
   auto&v=V[e.child];
   if(v.depth==-1){
    v.depth=z.depth+1;
    for(int x=0;x<=FULL;x++)if(z.ordinary[x])v.ordinary[e.gate(x)]=1;
   }else check(v.depth==z.depth+1,"depth");
  }
 }
 check(V[0].depth==26&&V[0].ordinary.count()==1,"leaf");
}
struct Rows {
 S a[36]={}; int n=0;
 void unique_rows(){
  sort(a,a+n);
  n=unique(a,a+n)-a;
 }
 Rows child(const Edge&e,bool after)const{
  Rows t;
  const auto& v=V[e.child];
  for(int i=0;i<n;i++){
   int x=e.gate(a[i]);
   if(!after||!v.ordinary[x])t.a[t.n++]=x;
  }
  t.unique_rows();return t;
 }
 Rows add(int j,int u)const{
  Rows t;
  for(int i=0;i<n;i++){
   int x=a[i]|1<<j;
   if(!V[u].ordinary[x])t.a[t.n++]=x;
  }
  return t;
 }
};
// Positive heights are one plus the longest number of gates from
// the indicated port to the input of the marked comparator. Zero
// means that port is outside the backward cone. Bits in a map value
// give possible counts of distinct strict base ancestors.
using Heights=array<uint8_t,N>;
using Details=map<Heights,U>;
vector<Details> cones(1);
struct Result {
 U times=0,slots=0,table=0;
 void add(int port){
  if(!table){
   check(cones.size()<100000,"cone budget");
   table=cones.size();cones.emplace_back();
  }
  Heights h{};h[port]=1;cones[table][h]|=1;
 }
 void append(const Edge&e,Result t){
  times|=t.times;
  if(t.table){
   if(!table){check(cones.size()<100000,"tables");table=cones.size();cones.emplace_back();}
   for(auto item:cones[t.table]){
    Heights h{};
    for(int i=0;i<N;i++)h[i]=item.first[e.p[i]];
    U counts=item.second;
    int d=max(h[e.i],h[e.j]);
    if(d){h[e.i]=h[e.j]=d+1;counts<<=1;}
    cones[table][h]|=counts;
   }
  }
  slots|=t.slots&4096;
  for(int i=0;i<N;i++)if(t.slots>>e.p[i]&1)
   slots|=(e.pairmask>>i&1)?4096:1<<i;
 }
};
struct Memo {
 S node, flags, n, rows[36];
 Result ans;
};
constexpr U H=1<<19;
Memo M[H];
uint64_t calls[2],active[2],insertions;


clock_t begin_time;
// Before the mark, compute all attainable cone signatures. After
// the mark only feasibility is needed. Front is the set of wires
// touched by layer two or by a subsequent ordinary gate.
Result solve(int u,int front,const Rows&E,bool after){
 auto&v=V[u];
 ++calls[after];
 if(((calls[0]+calls[1])&65535)==0)check(clock()-begin_time<=90*CLOCKS_PER_SEC&&calls[0]+calls[1]<=120000000,"work limit");
 if(after){
  // The ordinary image is collapsed at the leaf. A disagreement on
  // any fixed ordinary column cannot be corrected by a later edge.
  if(!u)return {E.n?0u:1u,0};
  for(int j=0;j<E.n;j++)
   if((E.a[j]&v.ones)!=v.ones||(E.a[j]&v.zeros))return {};
 }
 // A direct-mapped cache. All fields are tested, so an overwrite
 // or a hash collision changes running time only.
 int flags=front|(after?4096:0);
 U h=(u*72251u)^flags;
 for(int j=0;j<E.n;j++)h=h*134775813u+E.a[j];
 h^=h>>16;
 auto& m=M[h&(H-1)];
 if(m.node==u+1&&m.flags==flags&&m.n==E.n&&!memcmp(m.rows,E.a,sizeof(S)*E.n))return m.ans;
 active[after]++;
 Result r;
 if(!after){
  int can=FULL;
  for(int j=0;j<E.n;j++)can&=~E.a[j];
  for(;can;can&=can-1){
   int p=bit(can);++insertions;
   if(solve(u,front,E.add(p,u),true).times){
    r.times|=1u<<v.depth;
    r.slots|=1u<<p; r.add(p);
   }
  }
 }
 for(const auto&e:v.g)if(e.pairmask&front){
  Result t=solve(e.child,e.mv(front|e.pairmask),E.child(e,after),after);
  if(after&&t.times){r.times=1;break;}
  r.append(e,t);
 }
 m.node=u+1;m.flags=flags;m.n=E.n;memcpy(m.rows,E.a,sizeof(S)*E.n);m.ans=r;
 return r;
}
struct Seed {
 int m,kind,front=0,u=ROOT;
 Perm lab=ID;
 vector<pair<int,int>> gates;
 void add(int i,int j){
  int a=min(lab[i],lab[j]),b=max(lab[i],lab[j]);
  const auto&v=V[u];
  for(const auto&e:v.g)if(e.i==a&&e.j==b){
   for(int&z:lab)z=e.p[z];
   lab[i]=e.p[a];lab[j]=e.p[b];u=e.child;
   gates.push_back({i,j});return;
  }
  check(false,"canonical head missing");
 }
 Seed(int m0,int k0):m(m0),kind(k0){
  for(int i=0;i<m;i++)add(2*i,2*i+1);
  add(0,2);add(1,3);
  if(kind&1)add(4,6);
  if(kind&2)add(5,7);
  for(size_t t=m;t<gates.size();t++)front|=1<<lab[gates[t].first]|1<<lab[gates[t].second];
 }
 string orbit(int z)const{
  string s;
  for(int i=0;i<m;i++)s.push_back('0'+bits(z>>(2*i)&3));
  for(int i=0;i<4;i+=2)if(s[i]>s[i+1])swap(s[i],s[i+1]);
  if(kind==3&&s.substr(0,2)>s.substr(2,2))s=s.substr(2,2)+s.substr(0,2)+s.substr(4);
  sort(s.begin()+4,s.end());
  s.push_back('0'+bits(z>>(2*m)));
  return s;
 }
 Rows initial(int z)const{
  Rows t;
  for(int y=0;y<=FULL;y++)if(bits(y)==5&&(y&z)==z){
   int x=y;
   for(auto g:gates)x=ce(x,g.first,g.second);
   t.a[t.n++]=move_bits(x,lab);
  }
  check(t.n==36,"extra size");t.unique_rows();
  return t;
 }
};
void test(int m,int k){
 Seed s(m,k);set<string> seen;
 int total=0,hits=0;
 for(int i=0;i<10;i++)for(int j=i+1;j<11;j++)for(int l=j+1;l<12;l++){
  int z=(1<<i)|(1<<j)|(1<<l);
  auto key=s.orbit(z);
  if(!seen.insert(key).second)continue;
  ++total;
  Result a=solve(s.u,s.front,s.initial(z),false);
  int mask=a.slots&4096;
  for(int t=0;t<N;t++)if(a.slots>>s.lab[t]&1)mask|=1<<t;
  if(a.times){
   ++hits;map<int,U> history; map<pair<int,int>,U> layers;
   for(auto item:cones[a.table]){
    Heights h{};
    for(int t=0;t<N;t++)h[t]=item.first[s.lab[t]];
    U gates=item.second;
    for(auto it=s.gates.rbegin();it!=s.gates.rend();++it){
     int d=max(h[it->first],h[it->second]);
     if(d){h[it->first]=h[it->second]=d+1;gates<<=1;}
    }
    int need=0,d=4;
    for(int t=0;t<N;t++)if(h[t]){
     need|=1<<t;
     d=max(d,int(h[t]));
    }
    history[need]|=gates;
    // The three high outputs are freely assignable to the marked
    // inputs. Their arrival layers in the original network are 1,2,3.
    array<int,3> order={i,j,l};
    do{
     int layer=d;
     for(int t=0;t<3;t++)if(h[order[t]])layer=max(layer,h[order[t]]+1+t);
     for(U g=gates;g;g&=g-1)layers[{need,bit(g)}]|=1u<<layer;
    }while(next_permutation(order.begin(),order.end()));
   }
   for(auto item:layers)
    printf("layer %d %d %x%x%x %03x %d %08x\n",m,k,i,j,l,item.first.first,item.first.second,item.second);
   for(auto item:history)
    printf("cone %d %d %x%x%x %03x %d %d %08x\n",m,k,i,j,l,item.first,bits(item.first),bits(item.first&z),item.second);
  }
  printf("case %d %d %x%x%x %s %08x %04x\n",m,k,i,j,l,key.c_str(),a.times,mask);
 }
 printf("head %d %d %d %d\n",m,k,total,hits);
 fflush(stdout);
}
int main(int argc,char**argv){
 check(argc==2,"expected path to old6.graph");begin_time=clock();read_graph(argv[1]);
 for(int m=4;m<=6;m++)for(int k=1;k<=3;k++)if(m!=6||k==3){
  test(m,k);
 }
 cout<<"cone_tables "<<cones.size()<<endl; cout<<"calls "<<calls[0]<<" "<<calls[1]<<" computed "<<active[0]<<" "<<active[1]<<" insertions "<<insertions<<endl;
}
