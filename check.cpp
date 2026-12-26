// Standalone verifier for the T14 selection-network proof. C++14, no dependencies.
// It reads an explicit tree of allowed expansions. A missing branch must be
// discharged locally or by an exact, previously reached image. There is no
// fallback search, and the verifier reads no producer caches or logs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <iterator>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using namespace std;
using U = uint32_t;
using H = uint16_t;
using Byte = uint8_t;
constexpr int MAX_N=13, MAX_M=1716, MAX_B=29, MASKS=1<<MAX_N;

void require(bool v, const char* reason) {
    if (!v) throw runtime_error(reason);
}
int pop(unsigned v) {
    int count=0;
    for (; v; v&=v-1) ++count;
    return count;
}
int bit(unsigned v) {
    return __builtin_ctz(v);  // called only for nonzero words
}

// For a projected problem only the sorted column counts and row count
// are tested. Equality checks every field, independently of the hash.
using Counts = array<H,MAX_N>;
struct Profile {
    H rows;
    Counts columns;
    bool operator==(const Profile& b) const {
        return rows==b.rows && columns==b.columns;
    }
};
struct ProfileHash {
    size_t operator()(const Profile& p) const {
        U z=p.rows;
        for (H x:p.columns) z=(z^x)*16777619u;
        return z;
    }
};
using List = unordered_set<Profile,ProfileHash>;
struct Table {
    List layer[MAX_B+1];
    size_t size() const {
        size_t sum=0;
        for (auto &l:layer) sum+=l.size();
        return sum;
    }
};
Table profiles[MAX_N+1][7];
int bound[MAX_N+1][MAX_N+1];

struct Task { int n,k,budget; bool wantLive; };
// The first task excludes <=10. Intermediate tasks prove lower bounds
// and certify supersets of the profiles along every optimal computation.
const Task tasks[]={
    {7,3,10,false}, {8,4,14,true}, {9,4,17,true},
    {10,4,20,true}, {10,5,20,true}, {11,5,23,true},
    {12,6,26,true}, {11,4,23,true}, {12,5,26,true}, {13,6,29,false}
};

// Store entire relabelled image bit vectors. Slots contain offsets, never
// truncated image fingerprints. The directory grows without discarding entries.
class Proved {
    static constexpr unsigned pageBits=18, pageSize=1u<<pageBits;
    vector<unique_ptr<U[]>> chunks;
    vector<U> slots;
    U end=1, used=0;
    int width;
    U* data(U j) const {return chunks[j>>pageBits].get()+(j&(pageSize-1));}
    U position(const U* key) const {
        U a=0x811c9dc5u;
        for (int i=0;i<width;++i) a=(a^key[i])*16777619u;
        a^=a>>16;
        U m=U(slots.size()-1);
        for (U j=a&m;;j=(j+1)&m) {
            U id=slots[j];
            if (!id || memcmp(data(id)+1,key,width*sizeof(U))==0) return j;
        }
    }
    void grow() {
        vector<U> old;
        old.swap(slots);
        slots.resize(old.size()*2,0);
        for (U id:old) if (id) slots[position(data(id)+1)]=id;
    }
public:
    explicit Proved(int length):slots(16384),width(length) {}
    U lookup(const U* key) const {
        U id=slots[position(key)];
        return id ? data(id)[0] : 0;
    }
    void insert(const U* key, int d, bool possible) {
        if (3*used>=2*slots.size()) grow();
        U j=position(key);
        if (!slots[j]) {
            require(end<0x7fffffffU,"directory capacity exceeded");
            if ((end&(pageSize-1))+width+1>pageSize)
                end=(end+pageSize-1)&~(pageSize-1);
            if ((end>>pageBits)==chunks.size()) chunks.emplace_back(new U[pageSize]);
            slots[j]=end;
            memcpy(data(end)+1,key,width*sizeof(U));
            data(end)[0]=0;
            end+=width+1;
            ++used;
        }
        U &entry=data(slots[j])[0];
        U value=2u*(d+1)+unsigned(possible);
        if (!entry || value/2<entry/2) entry=value;
        else if (value/2==entry/2) entry|=value&1u;
    }
};

struct Row {
    H word;
    // Bit x means some input in the fiber of this word had bit x equal
    // to 0 (respectively 1). Both flags may be true.
    H can[2];
};
struct Route { Byte at,spent; };
struct Frame {
    Row rows[MAX_M];
    int length;
    Counts count;
    unsigned mixed;
    Route extreme[2][MAX_N];
    H lookup[MASKS];  // one plus row index for this expanded parent, 0 if absent
};
using Key=array<U,(MAX_M+31)/32>;

// This labelling rule is used only to find permutations for reusing subproofs.
// Even an arbitrary bijection of columns is safe because we store every bit.
U scatter(U a) {
    a=(a^(a>>16))*0x7feb352du;
    a=(a^(a>>15))*0x846ca68bu;
    return a^(a>>16);
}
struct Verifier {
    int n,k,B,limit[2];
    int words;
    H rankOf[MASKS];
    Table *sub[2]={nullptr,nullptr};
    bool dual[2]={false,false};
    unique_ptr<Proved> closed;
    Frame f[MAX_B+1]{};
    vector<Byte> proof;
    size_t cursor=0;
    uint64_t nodes=0,pairs=0,reuses=0,projections=0,leaves=0;
    unsigned perDepth[MAX_B+1]{};

    explicit Verifier(Task t): n(t.n),k(t.k),B(t.budget) {
        for (int side=0;side<=1;++side) {
            int w=n-1, r=k-side;
            if (n==7) {limit[side]=B+1;continue;}
            require(bound[w][r]!=0,"unproved smaller bound");
            limit[side]=B-bound[w][r];
            if (limit[side]==3 && min(r,w-r)>=4) {
                dual[side]=(r>w-r);
                sub[side]=&profiles[w][min(r,w-r)];
                require(!sub[side]->layer[0].empty(),"missing smaller table");
            }
        }
        Frame &root=f[0];
        unsigned full=(1u<<n)-1;
        for (unsigned v=0;v<=full;++v) if (pop(v)==k) {
            require(root.length<MAX_M,"too many words");
            rankOf[v]=H(root.length);
            root.rows[root.length++]={H(v),{H(full-v),H(v)}};
            for (int i=0;i<n;++i) root.count[i]+=H((v>>i)&1);
        }
        root.mixed=full;
        for (int i=0;i<n;++i)
            root.extreme[0][i]=root.extreme[1][i]={Byte(i),0};
        words=(root.length+31)/32;
        closed.reset(new Proved(words));
    }

    Profile profile(const Counts& c,int m,int removed=-1,bool complement=false) const {
        Profile out{H(m),{}};
        int j=0;
        for (int i=0;i<n;++i) if (i!=removed)
            out.columns[j++]=complement ? H(m-c[i]) : c[i];
        sort(out.columns.begin(),out.columns.begin()+j);
        return out;
    }

    void keyOf(const Frame& p,Key& key) const {
        array<int,MAX_N> order{};
        array<U,MAX_N> extra{};
        bool ties=false;
        for (int i=0;i<n;++i) {
            order[i]=i;
            if (p.mixed&(1u<<i))
                for (int j=0;j<i;++j) ties|=p.count[j]==p.count[i];
        }
        if (ties) {
            U salt[MAX_N];
            for (int i=0;i<n;++i) salt[i]=scatter(173+p.count[i]);
            for (int r=0;r<p.length;++r) {
                U sum=0, row=p.rows[r].word;
                for (U v=row;v;v&=v-1) sum+=salt[bit(v)];
                U color=scatter(sum);
                for (U v=row;v;v&=v-1) extra[bit(v)]+=color;
            }
        }
        sort(order.begin(),order.begin()+n,[&](int a,int b) {
            if (p.count[a]!=p.count[b]) return p.count[a]<p.count[b];
            if (extra[a]!=extra[b]) return extra[a]<extra[b];
            return a<b;
        });
        U mapping[MAX_N];
        for (int i=0;i<n;++i) mapping[order[i]]=1u<<i;
        fill_n(key.begin(),words,U(0));
        for (int r=0;r<p.length;++r) {
            U y=0;
            for (U x=p.rows[r].word;x;x&=x-1) y|=mapping[bit(x)];
            unsigned index=rankOf[y];
            key[index/32]|=1u<<(index%32);
        }
    }

    // Pair preimages by consulting the parent's word-to-row map. This is
    // deliberately different from the producer's output-bucket merge.
    bool child(int d,int a,int b) {
        const Frame &p=f[d-1];
        Frame &q=f[d];
        const U A=1u<<a, C=1u<<b, AC=A|C;
        bool direct=false,reverse=false;
        q.length=0;
        for (int r=0;r<p.length;++r) {
            Row x=p.rows[r];
            U pattern=x.word&AC;
            if (pattern==A) {
                reverse=true;
                x.word^=AC;
                unsigned at=p.lookup[x.word];
                if (at) {
                    x.can[0]|=p.rows[at-1].can[0];
                    x.can[1]|=p.rows[at-1].can[1];
                }
            } else if (pattern==C) {
                direct=true;
                if (p.lookup[x.word^AC]) continue;
            }
            q.rows[q.length++]=x;
        }
        if (!direct || !reverse) return false;
        if (U(q.length)>(1u<<(B-d))) return false;
        q.count.fill(0);
        for (int r=0;r<q.length;++r)
            for (U w=q.rows[r].word;w;w&=w-1) ++q.count[bit(w)];
        q.mixed=0;
        for (int i=0;i<n;++i) if (q.count[i] && q.count[i]<q.length)
            q.mixed|=1u<<i;
        if (pop(q.mixed)>2*(B-d)) return false;
        for (int s=0;s<2;++s) for (int x=0;x<n;++x) {
            Route t=p.extreme[s][x];
            if (AC&(1u<<t.at)) {
                t.at=Byte(s?b:a);
                ++t.spent;
            }
            if (int(t.spent)+int((q.mixed>>t.at)&1)>limit[s]) return false;
            q.extreme[s][x]=t;
        }
        return true;
    }

    // A forced path costs exactly three comparisons. Its projection must
    // occur on an optimal network on n-1 wires. Only a negative test cuts.
    bool excludedByProjection(const Frame& p,int d) const {
        for (int s=0;s<=1;++s) if (sub[s]) {
            for (int x=0;x<n;++x) {
                Route t=p.extreme[s][x];
                if (t.spent+int((p.mixed>>t.at)&1u)<3) continue;
                Counts counts{};
                int m=0;
                for (int r=0;r<p.length;++r) if (p.rows[r].can[s]&(1u<<x)) {
                    ++m;
                    for (U v=p.rows[r].word;v;v&=v-1) ++counts[bit(v)];
                }
                require(m && counts[t.at]==s*m,"invalid projection");
                if (t.spent==3) {
                    for (U v=p.mixed;v;v&=v-1) {
                        H c=counts[bit(v)];
                        if (!c || c==m) return true;
                    }
                }
                const auto& layer=sub[s]->layer[d-t.spent];
                if (layer.find(profile(counts,m,t.at,dual[s]))==layer.end()) return true;
            }
        }
        return false;
    }

    Byte peek() const {
        require(cursor<proof.size(),"truncated certificate");
        return proof[cursor];
    }
    void expect(unsigned v) {
        require(peek()==v,"unexpected certificate byte");
        ++cursor;
    }
    void remember(int d) {
        if (n<13) profiles[n][k].layer[d].insert(profile(f[d].count,f[d].length));
    }

    bool checkNode(int d) {
        Frame &p=f[d];
        require(d<B && p.length>1,"invalid expansion");
        ++nodes; ++perDepth[d];
        fill_n(p.lookup,1u<<n,H(0));
        for (int r=0;r<p.length;++r) p.lookup[p.rows[r].word]=H(r+1);
        bool possible=false;
        for (U left=p.mixed;left;left&=left-1) {
            int a=bit(left);
            for (U right=left&(left-1);right;right&=right-1) {
                int b=bit(right);
                ++pairs;
                if (!child(d+1,a,b)) continue;
                const Frame &q=f[d+1];
                if (q.length==1) {
                    ++leaves;
                    require(d+1==B,"a network beat the claimed bound");
                    remember(d+1);
                    possible=true;
                    continue;
                }
                Key key;
                keyOf(q,key);
                unsigned tag=unsigned(16*a+b);
                if (peek()==tag) {
                    ++cursor;
                    bool keep=checkNode(d+1);
                    closed->insert(key.data(),d+1,keep);
                    possible|=keep;
                } else {
                    U earlier=closed->lookup(key.data());
                    if (earlier && int(earlier/2)-1<=d+1) {
                        ++reuses;
                        // A strictly shorter equivalent prefix contradicts
                        // minimality. At equal length transfer the label.
                        if (int(earlier/2)-1==d+1) possible|=(earlier&1u)!=0;
                    } else if (excludedByProjection(q,d+1)) {
                        ++projections;
                    } else {
                        cerr<<"Uncovered gate at depth "<<d+1<<": "<<a<<","<<b
                            <<" near byte "<<cursor<<"\n";
                        throw runtime_error("missing proof");
                    }
                }
            }
        }
        expect(possible?255:0);
        if (possible) remember(d);
        return possible;
    }

    void verify(const string& folder,bool wantLive) {
        string path=folder+"/u"+to_string(n)+"_"+to_string(k)+".tree";
        ifstream in(path,ios::binary);
        require(bool(in),"cannot open tree");
        proof.assign(istreambuf_iterator<char>(in),istreambuf_iterator<char>());
        require(!in.bad(),"tree read error");
        for (char c:string("T14")) expect(c);
        expect(1);expect(n);expect(k);expect(B);
        bool possible=checkNode(0);
        require(cursor==proof.size(),"trailing bytes");
        require(possible==wantLive,"root label incorrect");
        require(!possible || leaves,"missing singleton");
        int lb=possible ? B : B+1;
        bound[n][k]=bound[n][n-k]=lb;
        // Any top-3 selector on m>=8 has a minimum path with >=2 gates:
        // the low output of the first gate is still mixed on weight three.
        if (n==7) for (int w=8;w<=10;++w)
            bound[w][3]=bound[w][w-3]=bound[w-1][3]+2;
        cout<<"U_"<<k<<"("<<n<<") >= "<<lb
            <<"  nodes="<<nodes<<" pairs="<<pairs<<" reuse="<<reuses
            <<" projected="<<projections<<" profiles="<<profiles[n][k].size()
            <<" singleton="<<leaves<<" bytes="<<proof.size()<<endl;
        if (n==13) {
            cout<<"Expanded by depth:";
            for (int i=0;i<=B;++i) cout<<" "<<perDepth[i];
            cout<<endl;
        }
    }
};
} // namespace

int main(int argc,char** argv) {
    if (argc>2) {cerr<<"usage: check [certificate_directory]\n";return 2;}
    string folder=argc==2?argv[1]:"cert";
    for (Task t:tasks) {
        try {
            unique_ptr<Verifier> v(new Verifier(t));
            v->verify(folder,t.wantLive);
        } catch (const exception& e) {
            cerr<<"REJECTED U_"<<t.k<<"("<<t.n<<"): "<<e.what()<<endl;
            return 1;
        }
    }
    cout<<"VERIFIED: U_6(13) >= 30"<<endl;
}

