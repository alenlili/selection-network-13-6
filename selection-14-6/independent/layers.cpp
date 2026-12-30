/* Independent, single-thread exhaustive exclusion on the weight-six layer.
   No image table, state equivalence, or certificate. C++14. */
#include <array>
#include <bitset>
#include <iostream>
#include <cstdlib>
#include <utility>
#include <algorithm>

using namespace std;
constexpr int N = 14, K = 6, B = 32, M = 3003;
using column = bitset<M>;
using columns = array<column,N>;
using counts = array<int,N*(N-1)/2>;
using heights = array<int,N>;
columns input;
array<column,91> both;
struct state {
    columns x;
    heights lo, hi;
    counts saved;
};
int nbits(int w) { return w ? 1+nbits(w & (w-1)) : 0; }
void inputs() {
    int m=0;
    for (int w=0;w<(1<<N);++w) if (nbits(w)==K) {
        for (int i=0;i<N;++i) if (w&(1<<i)) input[i].set(m);
        ++m;
    }
    if (m!=M) abort();
    int t=0;
    for (int i=0;i<N;++i) for (int j=0;j<i;++j) {
        both[t]=input[i]&input[j];
        if (both[t++].count()!=495) abort();
    }
    if (t!=91) abort();
}
// Return 0 if still open, otherwise the index of the exclusion rule.
int extend(const state& p,int i,int j,state& q) {
    const column &x=p.x[i], &y=p.x[j];
    column low=x&y, high=x|y;
    if (x==low || y==low) return 1;
    int l=max(p.lo[i],p.lo[j]); if (l>=0) ++l;
    int h=max(p.hi[i],p.hi[j]); if (h>=0) ++h;
    if (l+int(low.any())>2) return 2;
    if (h+int(!high.all())>3) return 3;
    q=p;
    q.x[i]=low; q.x[j]=high;
    q.lo[i]=l; q.hi[j]=h;
    q.lo[j]=q.hi[i]=-1;
    column left=x^low, right=y^low;
    int fixed=0;
    for (auto& c:q.x) fixed+=c.all();
    for (int t=0;t<91;++t) {
        if ((left&both[t]).none() || (right&both[t]).none()) ++q.saved[t];
        if (q.saved[t]+max(0,2-fixed)>6) return 4;
    }
    return 0;
}
long long rules[5], starts[B+1], levels[B+1], attempts;
pair<int,int> path[B];
void check(const state& s,int d) {
    for (const auto& c:s.x) if (c.any()&&!c.all()) return;
    cerr<<"UNEXCLUDED";
    for (int g=0;g<d;++g) cerr<<" "<<path[g].first<<","<<path[g].second;
    cerr<<endl;
    exit(1);
}
// 'used' is a partially chosen matching of the current layer.
// Every edge must touch the preceding layer, specified by 'prev'.
void enumerate(const state& s,int d,int prev,int used,int start,int level) {
    if (d==B) return;
    if (used) enumerate(s,d,used,0,0,level+1);
    for (int i=start;i<N;++i) for (int j=i+1;j<N;++j) {
        int e=(1<<i)|(1<<j);
        if ((used&e) || !(prev&e)) continue;
        state q;
        ++attempts;
        int r=extend(s,i,j,q);
        ++rules[r];
        if (!r) {
            path[d]={i,j};
            ++starts[d+1]; ++levels[level];
            check(q,d+1);
            enumerate(q,d+1,prev,used|e,i+1,level);
        }
    }
}
int main() {
    inputs();
    cout<<"First two layers: matching, high-high, high-fresh, open extensions"<<endl;
    state root{};
    root.x=input;
    check(root,0);
    // The first layer is a matching. The second layer cannot use a minimum.
    for (int m=1;m<=7;++m) for (int a=0;2*a<=m;++a)
        for (int b=0;b<=min(m-2*a,N-2*m);++b) if (a+b) {
            int d=0;
            for (int i=0;i<m;++i) path[d++]={2*i,2*i+1};
            for (int i=0;i<a;++i) path[d++]={4*i+1,4*i+3};
            for (int i=0;i<b;++i) path[d++]={4*a+2*i+1,2*m+i};
            state s=root;
            int mask=0,r=0;
            for (int k=0;k<d;++k) {
                state q;
                int i=path[k].first,j=path[k].second;
                if (k>=m) mask|=(1<<i)|(1<<j);
                r=extend(s,i,j,q);
                if (r) break;
                s=q;
                check(s,k+1);
            }
            long long before=rules[0];
            if (!r) enumerate(s,d,mask,0,0,3);
            cout<<m<<" "<<a<<" "<<b<<" "<<rules[0]-before<<" initial_cut="<<r<<endl;
        }
    cout<<"by gate count and by layer (from layer 3):\n";
    for (int d=1;d<=B;++d) if (starts[d]||levels[d])
        cout<<d<<" "<<starts[d]<<" "<<levels[d]<<"\n";
    cout<<"attempts "<<attempts<<" open, comparable, min, max, double";
    for (auto n:rules) cout<<" "<<n;
    cout<<"\nEXCLUDED <= 32\n";
}

