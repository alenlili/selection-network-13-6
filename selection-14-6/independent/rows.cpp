/* Independent row-wise replay for the L2 certificate. C++14, stdin. */
#include <algorithm>
#include <bitset>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <stdexcept>
#include <cstdint>
using namespace std;
constexpr int n=14, all=(1<<n)-1;
using Rows=bitset<1<<n>;
using Trace=uint64_t;
const string alphabet="0123456789abcd";
void need(bool b,const string& msg) { if (!b) throw runtime_error(msg); }
int wire(char c) {
    auto j=alphabet.find(c);
    need(j<n,"wire"); return 1<<j;
}
int wt(int x) {return bitset<n>(x).count();}
struct Row {
    int original, value;
    Trace move=0,stay=0;
    void gate(int a,int b,int k) {
        bool left=value&a, right=value&b;
        if (left && !right) { move|=Trace(1)<<k; value^=a|b; }
        if (!left && right) stay|=Trace(1)<<k;
    }
};
struct Node {
    int depth;
    vector<string> tokens;
    vector<Row> rows;
    Rows image;
    vector<int> targets;
};
vector<Node> nodes;
int indexOf(const string& s) {
    need(!s.empty() && s.size()<=9 && s.find_first_not_of("0123456789")==string::npos,"index");
    int i=stoi(s);
    need(i<int(nodes.size()),"index range"); return i;
}
int r=-1,edge=0,stats[5]={},shorter=0,margins[34]={},largest=0;
int main() try {
    vector<Row> layer;
    for (int x=0;x<=all;++x) if (wt(x)==6) layer.push_back({x,x});
    need(layer.size()==3003,"layer");
    string line;
    while (getline(cin,line)) {
        ++r;
        istringstream is(line);
        string word,token;
        need(bool(is>>word),"empty line");
        if (!r) need(word=="*","root");
        if (word=="*") word.clear();
        need(word.size()%2==0 && word.size()<64,"depth");
        nodes.emplace_back(); auto& v=nodes.back();
        v.depth=word.size()/2; largest=max(largest,v.depth);
        while (is>>token) v.tokens.push_back(token);
        need(v.tokens.size()==91,"branch count");
        v.rows=layer;
        for (int k=0;k<v.depth;++k) {
            int a=wire(word[2*k]),b=wire(word[2*k+1]);
            need(a!=b,"loop");
            for (auto& x:v.rows) x.gate(a,b,k);
        }
        for (auto& x:v.rows) v.image.set(x.value);
        need(v.image.count()>1,"singleton");
    }
    need(cin.eof() && !nodes.empty(),"file");
    for (r=0;r<int(nodes.size());++r) {
        Node& v=nodes[r]; edge=0;
        for (int a=1;a<=all;a*=2) for (int b=2*a;b<=all;b*=2) {
            auto& code=v.tokens.at(edge++);
            const bool neg=code[0]=='-', pos=code[0]=='+', pin=neg||pos;
            const bool ref=!pin && code!="=";
            int mask=0, target=-1, out[n]={}, base=0, m=0;
            if (pin) {
                for (size_t i=1;i<code.size();++i) mask|=wire(code[i]);
                need(int(code.size())==1+wt(mask) && (wt(mask)==1 || (pos&&wt(mask)==2)),"domain");
                base=neg?30:wt(mask)==1?29:26;
            }
            if (ref) {
                auto p=code.find('/');
                need(p!=string::npos && p+n+1==code.size(),"ref");
                target=indexOf(code.substr(0,p));
                int used=0;
                for (int k=0;k<n;++k) used|=out[k]=wire(code[p+1+k]);
                need(used==all,"bijection");
                need(nodes[target].depth<=v.depth+1,"depth increase");
                shorter+=nodes[target].depth<v.depth+1;
                v.targets.push_back(target);
            }
            Rows image;
            int seen0=0,seen1=0,pin0=0,pin1=0;
            Trace move=0,stay=0;
            for (Row x:v.rows) {
                Row reversed=x;
                x.gate(a,b,v.depth); reversed.gate(b,a,v.depth);
                bool different=bool(x.value&a)!=bool(x.value&b);
                need(reversed.value==(different?(x.value^(a|b)):x.value),"orientation");
                if (ref) {
                    int w=0;
                    for (int k=0;k<n;++k) if (x.value&out[k]) w|=1<<k;
                    image.set(w);
                } else {
                    seen0|=all^x.value; seen1|=x.value;
                    if ((x.original&mask)==(neg?0:mask)) {
                        ++m; move|=x.move; stay|=x.stay;
                        pin0|=all^x.value; pin1|=x.value;
                    }
                }
            }
            if (ref) {
                need(image==nodes[target].image,"image"); ++stats[0];
            } else if (pin) {
                need(m==(neg?1716:wt(mask)==1?1287:495),"pin size");
                int lost=1+v.depth-int(bitset<64>(move&stay).count());
                int diff=wt((seen0&seen1)&~(neg?pin1:pin0));
                int margin=base+lost+diff-32;
                need(margin>0,"insufficient saving");
                if (margin<34) ++margins[margin];
                ++stats[neg?2:wt(mask)==1?3:4];
            } else {
                need(!(((move&stay)>>v.depth)&1),"useful gate"); ++stats[1];
            }
        }
        need(edge==91,"coverage");
    }
    vector<bool> marked(nodes.size()); vector<int> todo(1,0); marked[0]=true;
    for (size_t i=0;i<todo.size();++i)
        for (int t:nodes[todo[i]].targets) if (!marked[t]) {marked[t]=true;todo.push_back(t);}
    cout<<"nodes "<<nodes.size()<<" reachable "<<todo.size()<<" max-depth "<<largest<<"\n";
    cout<<"branches "<<91*nodes.size()<<" both orientations "<<182*nodes.size()<<"\n";
    cout<<"ref perm - + ++"; for (int c:stats) cout<<" "<<c;
    cout<<" shorter-refs "<<shorter<<"\npin margins";
    for (int m=1;m<34;++m) if (margins[m]) cout<<" "<<m<<"="<<margins[m];
    cout<<"\nPASS\n";
} catch (const exception& ex) {
    cerr<<"rejected at node "<<r<<" edge "<<edge<<" ("<<ex.what()<<")\n"; return 1;
}
