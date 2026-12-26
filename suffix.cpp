// Independent 8/4 control. One bit per distinct prefix output on each wire.
// Enumerate ordered comparator strings as a tree, without merging any nodes.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
using namespace std;
using Vec=array<unsigned,8>;
using Path=array<pair<int,int>,10>;
const Path A={{{0,1},{0,2},{1,2},{1,3},{1,4},{3,4},{3,5},{0,3},{2,5},{6,7}}};
const Path B={{{0,1},{0,2},{1,2},{3,4},{0,3},{1,4},{3,5},{2,5},{2,6},{2,7}}};
void require(bool ok){if(!ok)throw runtime_error("counterexample check failed");}
Vec make_columns(const Path& path,const set<int>& expected){
    Vec input={0,0,0,0,1,1,1,1};
    set<int> rows;
    do {
        Vec z=input;
        for(auto g:path)if(z[g.first]>z[g.second])swap(z[g.first],z[g.second]);
        int word=0;
        for(int i=0;i<8;i++)word+=z[i]<<i;
        rows.insert(word);
    } while(next_permutation(input.begin(),input.end()));
    require(rows==expected && rows.size()==6);
    Vec lanes={},counts={};
    unsigned mask=1;
    for(int r:rows){
        for(int i=0;i<8;i++)if((r>>i)&1){lanes[i]|=mask;counts[i]++;}
        mask*=2;
    }
    sort(counts.begin(),counts.end());
    require(counts==Vec{0,1,2,2,4,4,5,6});
    return lanes;
}
void apply_gate(Vec& x,int i,int j){
    auto both=x[i]&x[j];
    x[j]|=x[i]; x[i]=both;
}
int singleton(const Vec& x){
    int v=0;
    for(int i=0;i<8;i++){
        if(x[i]==63) v+=1<<i;
        else if(x[i]) return -1;
    }
    return v;
}
struct Counts{
    unsigned n[5]={},hit[5]={};
    set<int> targets;
    void walk(Vec& x,unsigned d){
        ++n[d];
        int w=singleton(x);
        if(w>=0){++hit[d];targets.insert(w);}
        if(d==4)return;
        for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j){
            auto a=x[i],b=x[j];
            apply_gate(x,i,j);
            walk(x,d+1);
            x[i]=a;x[j]=b;
        }
    }
    void check(Vec prefix,char label){
        walk(prefix,0);
        unsigned m=1;
        for(int d=0;d<=4;d++){
            cout<<label<<" depth "<<d<<" strings "<<n[d]<<" solutions "<<hit[d]<<endl;
            require(n[d]==m);m*=56;
            if(d<4||label=='A')require(hit[d]==0);
        }
        if(label=='B'){
            require(hit[4]==384 && targets.size()==10);
            for(auto p:{13,24,36,37})apply_gate(prefix,p/10,p%10);
            require(singleton(prefix)==240);
            cout<<"B distinct final words "<<targets.size()<<" specific suffix output 240"<<endl;
        }
    }
};
int main(){
    Counts().check(make_columns(A,{54,60,180,184,228,240}),'A');
    Counts().check(make_columns(B,{114,120,178,184,228,240}),'B');
    cout<<"PASS exhaustively checked both prefixes and all directed suffixes of lengths 0 to 4"<<endl;
}
