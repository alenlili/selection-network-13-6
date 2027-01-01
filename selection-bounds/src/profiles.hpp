// Extract the exact necessary column-count profiles from the two verified L1 trees.
// This is an importer, not a substitute for verifying L1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <unordered_set>
using namespace std;
using U=uint32_t;
inline int take(U &x) { int i=__builtin_ctz(x); x&=x-1; return i; }
inline int weight(U x) { return __builtin_popcount(x); }
inline void need(bool test,const string& why) { if(!test)throw runtime_error(why); }
struct Tape {
    vector<unsigned char> data; size_t pos=0;
    Tape(const string& path,int n,int k,int s){
        ifstream f(path,ios::binary);
        need(bool(f),"open "+path);
        data.assign(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
        need(!f.bad(),"read "+path);
        for(int v : {84,49,52,1,n,k,s})expect(v);
    }
    int peek()const{ if(pos>=data.size())throw runtime_error("truncated");return data[pos]; }
    void expect(int v){if(peek()!=v)throw runtime_error("bad tag at "+to_string(pos));++pos;}
    void end(){need(pos==data.size(),"trailing data");}
};
using Profile=array<uint16_t,13>; // m then twelve occupancies in increasing order
struct Mix{
    size_t operator()(const Profile& a)const{
        U h=2166136261u;
        for(auto v:a)h=(h^v)*16777619u;
        return h;
    }
};
unordered_set<Profile,Mix> tables[2][27];
void collect(Tape &t,int e,int d,const vector<int> &rows){
    need(d<26 && rows.size()>1,"L1 depth");
    while(t.peek()!=255 && t.peek()!=0){
        int g=t.peek(); t.expect(g);
        int a=g/16,b=g%16;
        need(a<b&&b<12,"L1 comparator");
        vector<int> child=rows;
        for(auto &w:child)if((w>>a&1) && !(w>>b&1))w^=(1<<a)|(1<<b);
        sort(child.begin(),child.end());
        child.erase(unique(child.begin(),child.end()),child.end());
        collect(t,e,d+1,child);
    }
    if(t.peek()==255){
        Profile h={}; h[0]=rows.size();
        for(U w:rows)while(w)++h[1+take(w)];
        sort(h.begin()+1,h.end());
        tables[e][d].insert(h);
    }
    ++t.pos;
}
void importL1(const string& dir,int e){
    int k=6-e;
    Tape t(dir+"/u12_"+to_string(k)+".tree",12,k,26);
    vector<int> rows;
    for(int w=0;w<4096;++w)if(weight(w)==k)rows.push_back(w);
    collect(t,e,0,rows); t.end();
    Profile final={};final[0]=1;
    fill(final.end()-k,final.end(),1);
    tables[e][26].insert(final);
    size_t size=0;
    for(auto &s:tables[e]){need(!s.empty(),"empty L1 layer");size+=s.size();}
    cout<<"L1 12/"<<k<<" exact profiles "<<size<<endl;
    need(size==(e?135904:2121),"unexpected L1 size");
}
