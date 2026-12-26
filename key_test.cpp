// Link the actual reader into a diagnostic, using only its 7-wire base case as a premise.
// Compile with the release's delivery directory on the include path.
#define main unused_checker_entry
#include "check.cpp"
#undef main
#include <set>
using namespace std;
namespace {
struct Sample{ Profile counts; Key bits; };
Sample walk(Verifier& v,initializer_list<int> path,set<int> expected){
    int d=0;
    for(int t:path){
        auto &p=v.f[d];
        fill_n(p.lookup,1u<<v.n,H(0));
        for(int r=0;r<p.length;r++) p.lookup[p.rows[r].word]=H(r+1);
        require(v.child(++d,t/10,t%10),"prefix rejected");
    }
    auto& q=v.f[d];
    set<int> got;
    for(int r=0;r<q.length;r++) got.insert(q.rows[r].word);
    require(d==10&&got==expected&&q.length==6,"wrong prefix");
    Sample value{v.profile(q.count,q.length),{}};
    v.keyOf(q,value.bits);
    return value;
}
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    try{
        unique_ptr<Verifier> base(new Verifier({7,3,10,false}));
        base->verify(argv[1],false);
        unique_ptr<Verifier> reader(new Verifier({8,4,14,true}));
        Verifier& v=*reader;
        auto a=walk(v,{1,2,12,13,14,34,35,3,25,67},{54,60,180,184,228,240});
        auto b=walk(v,{1,2,12,34,3,14,35,25,26,27},{114,120,178,184,228,240});
        require(a.counts==b.counts,"profile mismatch");
        v.closed->insert(a.bits.data(),10,false);
        require(v.closed->lookup(a.bits.data())==22,"missing A");
        require(v.closed->lookup(b.bits.data())==0,"unsafe merge");
        v.closed->insert(b.bits.data(),10,true);
        require(v.closed->lookup(a.bits.data())==22&&v.closed->lookup(b.bits.data())==23,"label alias");
        cout<<"PASS same projection counts, separate exact keys and independent dead/live labels"<<endl;
    }catch(const exception& e){cerr<<e.what()<<endl; return 1;}
}
