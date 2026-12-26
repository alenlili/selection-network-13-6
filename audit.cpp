// Stand-alone second proof reader. C++14. No headers, tables or code from the solver.
// Certificate syntax is parsed separately. An edge number is a byte offset in a tree.
// The image of each explicit node is reconstructed in original input order.
// Every cache hit requires a bijection of columns and equality of the actual row sets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word = uint16_t;
using Id = uint32_t;
using Big = uint64_t;
constexpr int N=13, D=30, M=1716, V=8192;
void need(bool b, const char* what) { if(!b) throw runtime_error(what); }
int weight(unsigned w) { return __builtin_popcount(w); }
int first(unsigned w) { return __builtin_ctz(w); } // loops guarded by w != 0
Word moveBit(unsigned v, int a, int b) {
    unsigned t=((v>>a)&1u)&~(v>>b);
    return Word(v^(t<<a)^(t<<b));
}
struct Stage { int n,k,B; };
// Order by number of lines, then k. No expected answer, route cap or table flag in the input.
const Stage tasks[]={{7,3,10},{8,4,14},{9,4,17},{10,4,20},{10,5,20},
                     {11,4,23},{11,5,23},{12,5,26},{12,6,26},{13,6,29}};
string name(Stage s){ return "u"+to_string(s.n)+"_"+to_string(s.k); }
struct Tree {
    vector<unsigned char> data;
    size_t pos=7;
    Big vertices=0;
    unsigned read(){need(pos<data.size(),"unexpected EOF");return data[pos++];}
    void parse(int d,Stage s){
        need(d<s.B, "excess depth");
        ++vertices;
        unsigned last=0;
        for(;;){
            unsigned x=read();
            if(x==0 || x==255) return;
            need(last<x && x/16<x%16 && int(x%16)<s.n,"invalid edge or order");
            last=x;
            parse(d+1,s);
        }
    }
    Tree(const string& dir,Stage s) {
        ifstream fp(dir+"/"+name(s)+".tree",ios::binary|ios::ate);
        need(fp.good(),"missing certificate");
        auto length=fp.tellg();
        need(length>=8 && length<=16000000 && (length%2)==0,"invalid tree length");
        data.resize(size_t(length));
        fp.seekg(0);
        fp.read(reinterpret_cast<char*>(data.data()),length);
        need(fp.good() && fp.gcount()==length && fp.peek()==EOF && !fp.bad(),"read length");
        int h[]={'T','1','4',1,s.n,s.k,s.B};
        for(int i=0;i<7;++i) need(data[i]==h[i],"header");
        parse(0,s);
        need(pos==data.size() && vertices*2+6==pos,"trailing bytes or vertex count");
        pos=7;
    }
};

// Sorted exact profiles. One index for each depth and row count. No hashes.
using Counts=array<Word,N>;
struct Image {
    Word rows[M];
    int m=0;
    Counts col{};
    int varying=0;
    void append(Word w){
        need(m<M,"row capacity");
        rows[m++]=w;
        for(unsigned t=w;t;t&=t-1) ++col[first(t)];
    }
    void ready(int n){
        varying=0;
        for(int i=0;i<n;i++) if(col[i]!=0 && col[i]!=m) varying|=1<<i;
    }
    Counts sorted(int n,int skip=-1,bool dual=false) const{
        Counts r{};
        int j=0;
        for(int i=0;i<n;i++) if(i!=skip) r[j++]=Word(dual ? m-col[i] : col[i]);
        sort(r.begin(),r.begin()+j);
        return r;
    }
};
struct Profiles {
    int lb=0;
    vector<vector<Counts>> sets[D+1];
    void add(int n,int d,const Image& x) {
        auto& layer=sets[d];
        if(int(layer.size())<=x.m) layer.resize(x.m+1);
        layer[x.m].push_back(x.sorted(n));
    }
    bool contains(int d,int m, const Counts& key) const{
        need(d>=0 && d<=D,"wrong subdepth");
        if(m>=int(sets[d].size())) return false;
        const auto& s=sets[d][m];
        return binary_search(s.begin(),s.end(),key);
    }
    Big finish(Stage t, const string& dir){
        ofstream out;
        if(!dir.empty()){
            out.open(dir+"/"+name(t)+".profiles",ios::binary);
            need(out.good(),"profile output");
        }
        Big total=0;
        cout<<"profiles-by-depth";
        for(int d=0;d<=t.B;d++){
            Big count=0;
            for(size_t m=1;m<sets[d].size();m++){
                auto& s=sets[d][m];
                sort(s.begin(),s.end());
                s.erase(unique(s.begin(),s.end()),s.end());
                count+=s.size();
                if(!dir.empty()) for(const Counts& v:s){
                    out<<d<<" "<<m;
                    for(int i=0;i<t.n;i++) out<<" "<<v[i];
                    out<<"\n";
                }
            }
            cout<<" "<<count;
            total+=count;
        }
        if(!dir.empty()){out.close();need(out.good(),"writing table");}
        cout<<endl;
        return total;
    }
};
map<pair<int,int>,Profiles> database;
struct Arc { int a,b; };
struct Frame {
    Word trace[M]; // one word per original input, even when identical
    Image x;
    Word filter[2][N][M]; // lazily deduplicated restriction *before* the last gate
    int size[2][N]{};
    int at[2][N]{}, hits[2][N]{};
};
struct Unique {
    Id stamps[V]{};
    Id epoch=0;
    void reset(){ if(++epoch==0){fill(stamps,stamps+V,0u);epoch=1;} }
    bool add(Word x){ if(stamps[x]==epoch) return false; stamps[x]=epoch;return true; }
    bool has(Word x) const{return stamps[x]==epoch;}
};

// Reuse detector. Refinement by incidence of multisets of column degrees.
// The invariant is independent of wire numbers. Within tied color blocks we
// try explicit permutations. Store raw rows (no subset ranks or image bitmaps).
Id scramble(Id x){
    x^=x>>15;
    x*=0x2c1b3c6du;
    x^=x>>12;
    x*=0x297a2d39u;
    return x^(x>>15);
}
struct Representation {
    Word list[M];
    int m;
    unsigned tied; // bit i: sorted positions i-1 and i in the same active color block
    Id invariant;
};
struct Record {
    Id pos, next, hash;
    Word m, tied;
    unsigned char d, live;
};
struct Index {
    static constexpr Id block=131072;
    vector<unique_ptr<Word[]>> pages;
    vector<Record> record;
    vector<Id> heads;
    Id cursor=0;
    Id seed[M+1];
    Big clashes=0, permutations=0, mismatches=0, comparisons=0, longHits=0, permHits=0;
    Unique present;
    int n;
    explicit Index(int width,Big num):n(width){
        Id count=256;
        while(count<num) count*=2;
        heads.resize(count);
        record.reserve(size_t(num)+1);
        record.push_back(Record{});
        for(int i=0;i<=M;i++) seed[i]=scramble(0x9e3779b9u*Id(i+1));
    }
    void encode(const Image& x,Representation& r){
        Id base[N]{}, tint[N]{};
        int order[N]{};
        bool ties=false;
        for(int a=0;a<n;a++){
            order[a]=a;
            base[a]=seed[x.col[a]];
            if(x.varying&(1<<a))
                for(int b=0;b<a;b++) if(x.col[b]==x.col[a]) ties=true;
        }
        if(ties) for(int i=0;i<x.m;i++){
            Id mix=0;
            for(unsigned u=x.rows[i];u;u&=u-1) mix+=base[first(u)];
            Id c=scramble(mix);
            for(unsigned u=x.rows[i];u;u&=u-1) tint[first(u)]+=c;
        }
        auto before=[&](int a,int b){
            if(x.col[a]!=x.col[b]) return x.col[a]<x.col[b];
            return tint[a]<tint[b];
        };
        for(int i=1;i<n;i++){
            int j=i;
            while(j && before(i,order[j-1])){order[j]=order[j-1];--j;}
            order[j]=i;
        }
        Word mapBit[N]{};
        r.tied=0; r.m=x.m;
        unsigned seen=0;
        Id key=Id(x.m);
        for(int i=0;i<n;i++){
            int a=order[i];
            seen|=1u<<a;
            mapBit[a]=Word(1u<<i);
            if(i && (x.varying&(1<<a)) && !before(order[i-1],a)) r.tied|=1u<<i;
            key=scramble(key^base[a]^tint[a]);
            base[a]^=scramble(tint[a]);
        }
        need(seen+1==(1u<<n),"non-bijective labelling");
        // Row order independent bucket. It is never sufficient for a match.
        for(int i=0;i<x.m;i++){
            unsigned row=0; Id mix=0;
            for(unsigned u=x.rows[i];u;u&=u-1){
                int b=first(u);
                row|=mapBit[b]; mix+=base[b];
            }
            r.list[i]=Word(row);
            key+=scramble(mix);
        }
        r.invariant=key;
    }
    const Word* get(Id off) const {return pages.at(off/block).get()+off%block;}
    void save(const Representation& r,int d,bool live){
        if(cursor%block+unsigned(r.m)>block) cursor+=block-cursor%block;
        need(cursor<250000000u,"raw-row store quota");
        if(cursor/block==pages.size()) pages.emplace_back(new Word[block]);
        copy_n(r.list,r.m,pages.at(cursor/block).get()+cursor%block);
        Id& h=heads[r.invariant&(heads.size()-1)];
        record.push_back({cursor,h,r.invariant,Word(r.m),Word(r.tied),
                          (unsigned char)d,(unsigned char)live});
        h=Id(record.size()-1);
        cursor+=r.m;
    }
    bool match(const Representation& r, const Record& z) {
        const Word* old=get(z.pos);
        int j=0;
        for(;j<r.m && present.has(old[j]);j++){}
        if(j==r.m) return true;
        ++mismatches;
        if(!r.tied) return false;
        // Mixed-radix enumeration of all permutations within tied blocks.
        Word tr[N];
        for(int i=0;i<n;i++) tr[i]=Word(1u<<i);
        for(;;){
            unsigned rem=r.tied;
            bool advance=false;
            while(rem){
                int lo=first(rem)-1,hi=lo+1;
                while(rem&(1u<<hi)){rem^=1u<<hi;hi++;}
                if(next_permutation(tr+lo,tr+hi)){advance=true;break;}
            }
            if(!advance) return false;
            ++permutations;
            int i=0;
            for(;i<r.m;i++){
                Word u=0;
                for(unsigned v=old[i];v;v&=v-1) u|=tr[first(v)];
                if(!present.has(u)) break;
            }
            if(i==r.m){++permHits;return true;}
        }
    }
    // Every linked entry was already closed in postorder. No in-progress target.
    int find(const Representation& r,int d){
        bool filled=false;
        int result=-1;
        for(Id j=heads[r.invariant&(heads.size()-1)];j;j=record[j].next){
            const auto& z=record[j];
            if(z.hash!=r.invariant || r.m!=z.m || r.tied!=z.tied){++clashes;continue;}
            if(!filled){
                present.reset();
                for(int i=0;i<r.m;i++) need(present.add(r.list[i]),"repeated mapped row");
                filled=true;
            }
            ++comparisons;
            if(!match(r,z)) continue;
            if(z.d>d){++longHits;continue;}
            if(z.d<d) return 2;
            if(result<0) result=z.live;
            else need(result==int(z.live),"inconsistent labels at equal cost");
        }
        return result;
    }
};
struct Reader {
    Stage task;
    int n,k,B;
    Tree tree;
    Index index;
    Profiles& result;
    Profiles* sub[2]{};
    bool dual[2]{};
    int cap[2]{};
    Frame f[D+1];
    Word inputs[M];
    int total=0;
    Unique seen;
    Arc arcs[D+1]{};
    Big byDepth[D+1]{},liveDepth[D+1]{},all=0, inactive=0, direction=0, cardinal=0, touch=0;
    Big route[2]{}, missing[2]{}, redundant[2]{}, tests[2]{}, merges[3]{};
    Big singleton=0, liveChecks=0, visited=0, projections[2][2]{}, fixedInputs=0;
    string fault;
    Reader(Stage s,string dir,string bad): task(s), n(s.n), k(s.k), B(s.B),tree(dir,s),
        index(n,tree.vertices),result(database[{n,k}]),fault(bad) {
        need(!result.lb && k<=n-k && B<D,"stage");
        cout<<"BEGIN "<<name(s)<<" B="<<B<<" bytes="<<tree.data.size();
        for(int e=0;e<2;e++){
            if(n==7){cap[e]=B+1;continue;}
            int a=k-e, b=n-1-a;
            dual[e]=a>b;
            auto& p=database.at({n-1,min(a,b)});
            need(p.lb>0,"unproved predecessor");
            cap[e]=B-p.lb;
            cout<<" side"<<e<<"="<<n-1<<"/"<<min(a,b)<<(dual[e]?"*":"")<<"/lb"<<p.lb<<"/cap"<<cap[e];
            if(cap[e]==3 && !p.sets[0].empty()){
                sub[e]=&p; cout<<"/table";
            }
        }
        for(int w=0;w<(1<<n);w++) if(weight(w)==k){
            need(total<M,"input bound");
            inputs[total++]=Word(w);
        }
        cout<<" inputs="<<total<<endl;
    }
    string path(int d) const {
        string s;
        for(int j=1;j<=d;j++) s+=" "+to_string(arcs[j].a)+":"+to_string(arcs[j].b);
        return s;
    }
    // Rebuild routes from the concrete gate sequence at each explicit prefix.
    // The candidate's final step is evaluated below without modifying this frame.
    void prepare(int d){
        Frame& p=f[d];
        p.x=Image{};
        seen.reset();
        for(int j=0;j<total;j++){
            Word w=d?moveBit(f[d-1].trace[j],arcs[d].a,arcs[d].b):inputs[j];
            p.trace[j]=w;
            if(seen.add(w)) p.x.append(w);
        }
        p.x.ready(n);
        for(int e=0;e<2;e++) for(int x=0;x<n;x++){
            int i=x,h=0;
            for(int l=1;l<=d;l++){
                Arc g=arcs[l];
                if(i==g.a || i==g.b){++h;i=e?g.b:g.a;}
            }
            p.at[e][x]=i;
            p.hits[e][x]=h;
            p.size[e][x]=0;
        }
    }
    // Restrict the original inputs, then apply the last comparator. Identical
    // words may be collapsed either before or after a deterministic operation.
    void restrictInput(Frame& p,int x,int e){
        if(p.size[e][x]) return;
        seen.reset();
        int count=0;
        for(int i=0;i<total;i++) if(((inputs[i]>>x)&1)==e){
            Word w=p.trace[i]; ++count;
            if(seen.add(w)) p.filter[e][x][p.size[e][x]++]=w;
        }
        need(n*count==total*(e?k:n-k),"restriction size");
        fixedInputs+=count;
    }
    struct Demand {int x,i,h,e;};
    bool reject(int d,const Image& y, Demand* constraints, int num,bool mandatory){
        Frame& p=f[d-1];
        Arc g=arcs[d];
        for(int q=0;q<num;q++){
            Demand u=constraints[q];
            int e=u.e, x=u.x;
            restrictInput(p,x,e);
            seen.reset();
            Image cut;
            for(int l=0;l<p.size[e][x];l++){
                Word v=moveBit(p.filter[e][x][l],g.a,g.b);
                if(seen.add(v)) cut.append(v);
            }
            need(cut.m && cut.col[u.i]==e*cut.m,"projection not fixed");
            need(u.h==2 || u.h==3,"projection trigger");
            ++tests[e];
            ++projections[e][u.h-2];
            int width=n-1;
            Counts key=cut.sorted(n,u.i,dual[e]);
            const auto& pred=*sub[e];
            int depth=d-u.h;
            need(depth>=0 && depth<=pred.lb && B-d>=pred.lb-depth,"projected budget");
            bool useless=false;
            if(u.h==3){
                cut.ready(n);
                useless=bool(y.varying & ~cut.varying);
            }
            bool absent=!pred.contains(depth,cut.m,key);
            if(useless || absent){
                if(mandatory || fault=="accept-projection"){
                    cerr<<"projection rejected a required edge at"<<path(d)<<" x="<<x
                        <<" e="<<e<<" line="<<u.i<<" h="<<u.h<<" subdepth="<<depth<<endl;
                    throw runtime_error("missing projection support");
                }
                Big& kind=useless?redundant[e]:missing[e];
                if(!kind && n==13){
                    cout<<"sample "<<(useless?"redundant":"absent")<<" path"<<path(d)
                        <<" side="<<e<<" x="<<x<<" i="<<u.i<<" h="<<u.h<<" subdepth="<<depth
                        <<" m="<<cut.m<<" cols";
                    for(int j=0;j<width;j++) cout<<" "<<key[j];
                    cout<<endl;
                }
                ++kind; return true;
            }
        }
        return false;
    }
    // A terminal is implicit. Callers may only receive true via such a leaf
    // or via a complete, already proven live prefix at exactly the same depth.
    bool gate(int d,int a,int b,bool child){
        Frame& p=f[d-1];
        const Image& x=p.x;
        int A=1<<a,C=1<<b;
        arcs[d]={a,b};
        bool ab=false,ba=false;
        Image y;
        seen.reset();
        for(int j=0;j<x.m;j++){
            Word v=x.rows[j];
            int pat=v&(A|C);
            ab|=pat==A; ba|=pat==C;
            Word w=moveBit(v,a,b);
            if(seen.add(w)) y.append(w);
        }
        if(!ab || !ba){need(!child,"expanded passthrough");++direction;return false;}
        need(y.m*2>=x.m && y.m<=x.m,"illegal contraction");
        int r=B-d;
        need(r>=0 && r<30,"budget exhausted");
        if(unsigned(y.m)>(1u<<r)){need(!child,"expanded row bound");++cardinal;return false;}
        y.ready(n);
        if(weight(y.varying)>2*r){need(!child,"expanded activity bound");++touch;return false;}
        Demand work[2*N];
        int count=0;
        for(int e=0;e<2;e++) for(int j=0;j<n;j++){
            int i=p.at[e][j],h=p.hits[e][j];
            if(i==a || i==b){i=e?b:a;h++;}
            int minCost=h+((y.varying>>i)&1);
            if(minCost>cap[e]){
                need(!child,"expanded path violation");++route[e];return false;
            }
            if(sub[e] && minCost==cap[e]) work[count++]={j,i,h,e};
        }
        if(y.m==1){
            need(!child && d==B,"early terminal or spurious edge");
            reject(d,y,work,count,true);
            if(!singleton) cout<<"terminal"<<path(d)<<" out="<<y.rows[0]<<endl;
            ++singleton;
            result.add(n,d,y);
            return true;
        }
        Representation s;
        index.encode(y,s);
        if(child){
            ++tree.pos;
            reject(d,y,work,count,true);
            bool ok=node(d,y);
            index.save(s,d,ok);
            return ok;
        }
        int reuse=index.find(s,d);
        if(reuse>=0){
            ++merges[reuse];
            if(reuse==1){
                ++liveChecks;
                // Audit the transferred label using the *current* route history.
                reject(d,y,work,count,true);
            }
            return reuse==1;
        }
        if(reject(d,y,work,count,false)) return false;
        cerr<<"uncovered gate"<<path(d)<<" near byte "<<tree.pos<<endl;
        throw runtime_error("incomplete proof");
    }
    bool node(int d,const Image& expected){
        ++visited;
        ++byDepth[d];
        if(visited%250000==0) cout<<"progress "<<name(task)<<" "<<visited<<" rows="<<index.cursor<<endl;
        need(d<B,"depth");
        prepare(d);
        const Image& x=f[d].x;
        if(d){
            need(x.m==expected.m && x.col==expected.col,"image mismatch");
            for(int j=0;j<expected.m;j++) need(seen.has(expected.rows[j]),"trace disagreement");
        }
        need(x.m>1,"explicit terminal");
        bool ok=false;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
            ++all;
            bool edge=(tree.data.at(tree.pos)==16*i+j);
            if(!((x.varying>>i)&1) || !((x.varying>>j)&1)){
                need(!edge,"inactive child");
                ++inactive;continue;
            }
            bool value=gate(d+1,i,j,edge);
            if(value) ok=true;
        }
        unsigned char tag=tree.read();
        if(tag!=(ok?255:0)){
            cerr<<"wrong label at byte "<<tree.pos-1<<" path"<<path(d)<<endl;
            throw runtime_error("bad node label");
        }
        if(ok){++liveDepth[d];result.add(n,d,x);}
        return ok;
    }
    int audit(const string& out){
        bool possible=node(0,Image{});
        need(tree.pos==tree.data.size() && visited==tree.vertices,"coverage");
        need(index.record.size()==visited,"missing postorder entry");
        need(all==visited*n*(n-1)/2,"pair accounting");
        Big cut=redundant[0]+redundant[1]+missing[0]+missing[1];
        Big hits=merges[0]+merges[1]+merges[2];
        need(all==inactive+direction+cardinal+touch+route[0]+route[1]+hits+cut+singleton+visited-1,
             "gate partition");
        need(possible==(singleton!=0),"live root");
        cout<<"nodes-by-depth";
        for(int i=0;i<=B;i++) cout<<" "<<byDepth[i];
        cout<<"\nlive-by-depth";
        for(int i=0;i<=B;i++) cout<<" "<<liveDepth[i];
        cout<<endl;
        Big prof=result.finish(task,out);
        result.lb=B+!possible;
        cout<<"partition inactive="<<inactive<<" passthrough="<<direction<<" rowBound="<<cardinal
            <<" activeBound="<<touch<<" minRoute="<<route[0]<<" maxRoute="<<route[1]
            <<" equalDead="<<merges[0]<<" equalLive="<<merges[1]<<" shorter="<<merges[2]
            <<" minMissing="<<missing[0]<<" maxMissing="<<missing[1]
            <<" minRedundant="<<redundant[0]<<" maxRedundant="<<redundant[1]<<endl;
        cout<<"references comparisons="<<index.comparisons<<" bucketCollisions="<<index.clashes
            <<" differentRows="<<index.mismatches<<" permutations="<<index.permutations
            <<" permHits="<<index.permHits<<" longerIgnored="<<index.longHits<<endl;
        cout<<"probes minH2="<<projections[0][0]<<" minH3="<<projections[0][1]
            <<" maxH2="<<projections[1][0]<<" maxH3="<<projections[1][1]
            <<" liveTransfersChecked="<<liveChecks<<" restrictedInputs="<<fixedInputs<<endl;
        cout<<"PASS "<<name(task)<<" lb="<<result.lb<<" nodes="<<visited<<" all="<<all
            <<" pairs="<<all-inactive<<" reuse="<<hits<<" projected="<<cut<<" profiles="<<prof
            <<" singleton="<<singleton<<" root="<<possible<<endl;
        return result.lb;
    }
};
int main(int argc,char** argv){
    if(argc<2 || argc>4){cerr<<"usage: audit CERT [OUTPUT_DIR|-] [remove-profile|accept-projection]"<<endl;return 2;}
    string out=argc>=3 && string(argv[2])!="-" ? argv[2]:"";
    string fault=argc==4?argv[3]:"";
    for(Stage task:tasks) try {
        unique_ptr<Reader> r(new Reader(task,argv[1],fault));
        int lower=r->audit(out);
        if(task.n==7) for(int w=8;w<=10;w++){
            lower+=2;
            database[{w,3}].lb=lower;
            cout<<"derived "<<w<<"/3 lb="<<lower<<endl;
        }
        if(task.n==8 && fault=="remove-profile"){
            auto& layers=database.at({8,4}).sets;
            for(auto& layer:layers) for(auto& row:layer) row.clear();
        }
    } catch(const exception& e) {
        cerr<<"REJECT "<<name(task)<<" "<<e.what()<<endl;
        return 1;
    }
    if(!fault.empty()){cerr<<"fault did not trigger"<<endl;return 2;}
    int answer=database.at({13,6}).lb;
    if(answer<30){cerr<<"counterexample within 29"<<endl;return 1;}
    cout<<"INDEPENDENT LOWER BOUND U_6(13) >= "<<answer<<endl;
    return 0;
}
