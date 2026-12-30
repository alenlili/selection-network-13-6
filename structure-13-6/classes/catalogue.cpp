// Stream canonical port circuits in index order. Optional independent check of
// all linear-extension masses. Does not call the orbit-counting recurrence.
#define COUNTER_LIBRARY
#include "counter.cpp"
#include <map>
#include <tuple>
#include <cstdlib>

constexpr int D=40, R=N/2;
using Pair=uint16_t;
Pair keyOf(int a,int b){return (std::min(a,b)<<8)|std::max(a,b);}
struct Prefix{
    int u, count, threshold, kernel;
    Perm port;
    vector<Perm> group;
};
using Row=array<Pair,R>;
struct Block{
    Row row;
    array<int,R> low,high;
};
using Bucket=std::tuple<int,int,int,int,int,int,int,int>;
struct Total{U number=0;Big orders;};
std::map<Bucket,Total> spectrum;
std::unordered_map<U,bool> attainable;
Pair sequence[D];
U maximum, emitted=0, expanded=0;
bool extension_mode,star_mode=false;
int firstSize,secondLo,secondHi,secondCross,secondFresh,secondDouble;
FILE *output=nullptr;

// True iff there is a completion with no new minimal comparison on two cold ports.
bool can(int u,int hot){
    if(!graph[u].head)return true;
    hot&=graph[u].active;
    if(!hot)return false;
    if(hot==graph[u].active)return true;
    U key=(U(u)<<N)|hot;
    auto found=attainable.find(key);
    if(found!=attainable.end())return found->second;
    for(uint32_t j=graph[u].head;j;j=arcs[j].next){
        const Edge& e=arcs[j];int touched=(1<<e.a())|(1<<e.b());
        if(!(touched&hot))continue;
        int now=0;
        for(int t=hot|touched;t;t&=t-1)now|=1<<e.move(__builtin_ctz(t));
        if(can(e.v,now)){attainable.emplace(key,true);return true;}
    }
    attainable.emplace(key,false);return false;
}

// Dynamic programming over order ideals. Both omissions and collisions are safe:
// two keys are compared in full; an overwritten memo entry is just recomputed.
constexpr int BITS=13;
struct Cell{U ideal,value;U stamp;};
Cell table[1<<BITS];
U parents[D],successors[D];
U linear(U done,U available){
    if(!available)return 1;
    const U h=(done*0x9e3779b97f4a7c15ULL)>>(64-BITS);
    auto &entry=table[h];
    if(entry.stamp==emitted&&entry.ideal==done)return entry.value;
    U answer=0;
    for(U t=available;t;t&=t-1){
        int a=__builtin_ctzll(t);
        U bit=U(1)<<a,next=available^bit,after=done|bit;
        for(U r=successors[a];r;r&=r-1){
            int b=__builtin_ctzll(r);
            if(!(parents[b]&~after))next|=U(1)<<b;
        }
        U count=linear(after,next);
        check(count<=~U(0)-answer,"linear extension overflow");
        answer+=count;
    }
    entry={done,answer,emitted};
    return answer;
}
U extensions(int skip){
    U sources=0;
    for(int i=0;i<m;i++)parents[i]=successors[i]=0;
    for(int i=skip;i<m;++i){
        for(int shift:{8,0}){
            int q=(sequence[i]>>shift)&255;
            if(q>2*skip){
                int a=(q-1)/2;
                check(a<i,"invalid port");
                parents[i]|=U(1)<<a;
                successors[a]|=U(1)<<i;
            }
        }
        if(!parents[i])sources|=U(1)<<i;
    }
    return linear(0,sources);
}

// Recover true ASAP layers, independent of the chosen serialization of a prefix.
int shape(){
    int level[D]={},source[D]={},seen=0,tallest=0;
    int together[R][R]={};
    secondLo=secondHi=secondCross=secondFresh=secondDouble=0;
    for(int i=0;i<m;i++){
        int x=sequence[i]>>8,y=sequence[i]&255;
        int h=1+std::max(x?level[(x-1)/2]:0,y?level[(y-1)/2]:0);
        level[i]=h;tallest=std::max(h,tallest);
        if(h==1){check(seen<R,"too many roots");source[i]=seen++;}
        if(h==2){
            if(!x){
                if(star_mode&&(y&1))check(y==1,"second low overlap at another source");
                ++secondFresh;
            }else{
                int a=source[(x-1)/2],b=source[(y-1)/2];
                if(together[a][b]++)++secondDouble;
                if((x^y)&1)++secondCross;
                else if(x&1)++secondLo;
                else ++secondHi;
            }
        }
    }
    check(seen==firstSize,"first size");
    return tallest;
}

void save(const Prefix& s,int depth){
    ++emitted;
    check(s.count==m,"wrong terminal");
    if(star_mode)depth=shape();
    int aut=s.kernel*int(s.group.size());
    auto& bucket=spectrum[std::make_tuple(firstSize,secondLo,secondHi,secondCross,
                                          secondFresh,secondDouble,depth,aut)];
    ++bucket.number;
    if(extension_mode)bucket.orders+=Big(extensions(star_mode?3:0));
    if(output){
        int labels[2*D+1]={},fresh=0;
        for(int j=0;j<m;++j){
            int x=sequence[j]>>8,y=sequence[j]&255;
            int a=x?labels[x]:fresh++, b=y?labels[y]:fresh++;
            if(b<a)std::swap(a,b);
            labels[2*j+1]=a;labels[2*j+2]=b;
            check(a<b&&b<n,"bad decoded wire");
            if(std::fputc(16*a+b,output)==EOF)throw std::runtime_error("write");
        }
        check(fresh==n,"unused inputs");
    }
}

void walkLayer(const Prefix& s,int depth);

struct Layer{
    const Prefix& start;
    int depth;
    int coord[2*D+1]={},fresh[N]={},freeCount=0;
    Pair choices[N*(N-1)/2];int size=0;
    Block block{};
    Layer(const Prefix& s,int d):start(s),depth(d){
        for(int i=0;i<n;++i){
            int q=s.port[i];
            if(q)coord[q]=i;
            else fresh[freeCount++]=i;
        }
        for(uint32_t j=graph[s.u].head;j;j=arcs[j].next){
            const Edge &e=arcs[j];
            int l=s.port[e.a()],h=s.port[e.b()];
            if(std::max(l,h)>s.threshold)choices[size++]=keyOf(l,h);
        }
        std::sort(choices,choices+size);
        size=int(std::unique(choices,choices+size)-choices);
    }

    bool least(int r, int v,const Perm& pos, Prefix& out){
        const Perm& p=start.port;
        int mass=0;
        for(auto& s:start.group){
            int order[R];Pair moved[R];
            for(int j=0;j<r;j++){
                Pair value=keyOf(p[s[block.low[j]]],p[s[block.high[j]]]);
                int q=j;
                while(q>0&&value<moved[q-1]){
                    order[q]=order[q-1];moved[q]=moved[q-1];--q;
                }
                moved[q]=value;order[q]=j;
            }
            bool equal=true;
            for(int j=0;j<r;++j){
                if(moved[j]<block.row[j])return false;
                if(moved[j]>block.row[j]){equal=false;break;}
            }
            if(!equal)continue;
            ++mass;
            Perm t=identity;
            for(int i=0;i<n;i++)
                if((graph[v].active>>pos[i])&1)t[pos[i]]=pos[s[i]];
            for(int j=0;j<r;j++){
                int a=pos[block.low[order[j]]],b=pos[block.high[order[j]]];
                if((graph[v].active>>a)&1)t[a]=pos[block.low[j]];
                if((graph[v].active>>b)&1)t[b]=pos[block.high[j]];
            }
            check(isperm(t),"stabilizer action");
            out.group.push_back(t);
        }
        check(mass,"identity missing");
        if(mass>1){
            std::sort(out.group.begin(),out.group.end());
            out.group.erase(std::unique(out.group.begin(),out.group.end()),out.group.end());
        }
        check(mass%out.group.size()==0,"kernel");
        out.kernel=start.kernel*(mass/int(out.group.size()));
        return true;
    }

    void annotate(int r){
        secondLo=secondHi=secondCross=secondFresh=secondDouble=0;
        bool pairs[R][R]={};
        for(int j=0;j<r;j++){
            int a=block.row[j]>>8,b=block.row[j]&255;
            if(!a){++secondFresh;continue;}
            if(pairs[(a-1)/2][(b-1)/2])++secondDouble;
            pairs[(a-1)/2][(b-1)/2]=true;
            if((a^b)&1)++secondCross;
            else if(a&1)++secondLo;
            else ++secondHi;
        }
    }

    void enumerate(int j0,int r,int f,int used,int node,const Perm& ix){
        for(int j=j0;j<size&&emitted<maximum;j++){
            int x=choices[j]>>8,y=choices[j]&255;
            if(!x&&f==freeCount)continue;
            int a=x?coord[x]:fresh[f],b=coord[y];
            int mask=(1<<a)|(1<<b);
            if(mask&used)continue;
            uint32_t ei=findgate(node,ix[a],ix[b]);
            if(!ei)continue;
            const Edge& e=arcs[ei];
            if(ix[a]!=e.a())std::swap(a,b);
            Perm next{};
            for(int i=0;i<n;i++)next[i]=e.move(ix[i]);
            block.row[r]=choices[j];
            block.low[r]=a;block.high[r]=b;
            Prefix t{};
            int v=int(e.v);
            if(!least(r+1,v,next,t))continue;
            int hot=0;
            for(int w=used|mask;w;w&=w-1)hot|=1<<next[__builtin_ctz(w)];
            if(can(v,hot)){
                t.u=v;t.count=start.count+r+1;t.threshold=2*start.count;
                for(int i=0;i<n;i++)t.port[next[i]]=start.port[i];
                for(int i=0;i<=r;i++){
                    t.port[next[block.low[i]]]=t.threshold+2*i+1;
                    t.port[next[block.high[i]]]=t.threshold+2*i+2;
                    sequence[start.count+i]=block.row[i];
                }
                if(depth==1&&!star_mode)annotate(r+1);
                walkLayer(t,depth+1);
            }
            if(r+1<R&&emitted<maximum)
                enumerate(j+1,r+1,f+(!x),used|mask,v,next);
        }
    }
};
void walkLayer(const Prefix& s,int depth){
    if(!graph[s.u].head){save(s,depth);return;}
    ++expanded;
    Layer layer(s,depth);
    layer.enumerate(0,0,0,0,s.u,identity);
}
void catalog(){
    int u=root;Perm pos=identity,port{};
    int fixedInputs=star_mode?4:0,fixedGates=star_mode?3:0;
    if(star_mode){
        port[0]=5;port[1]=2;port[2]=4;port[3]=6;
        sequence[0]=0;sequence[1]=1;sequence[2]=3;
    }
    for(int d=star_mode?0:1;d<=(n-fixedInputs)/2&&emitted<maximum;++d){
        if(d){
            uint32_t ei=findgate(u,pos[fixedInputs+2*d-2],pos[fixedInputs+2*d-1]);
            if(!ei)break;
            const Edge& e=arcs[ei];
            port[e.a()]=2*(d+fixedGates)-1;port[e.b()]=2*(d+fixedGates);
            Perm temp{};
            for(int i=0;i<n;i++){
                temp[e.move(i)]=port[i];
                pos[i]=e.move(pos[i]);
            }
            port=temp;u=e.v;
            sequence[d+fixedGates-1]=0;
        }
        int mask=0;
        for(int i=0;i<n;i++)if(port[i])mask|=1<<i;
        if(!can(u,mask))continue;
        Prefix s{};s.u=u;s.count=d+fixedGates;s.port=port;s.kernel=1;
        int index[2*D+1]={},order[R];
        for(int i=0;i<n;i++)index[port[i]]=i;
        for(int i=0;i<d;i++)order[i]=i;
        do{
            Perm sig=identity;
            for(int i=0;i<d;i++)for(int j=1;j<=2;j++)
                sig[index[2*(fixedGates+i)+j]]=index[2*(fixedGates+order[i])+j];
            s.group.push_back(sig);
        }while(std::next_permutation(order,order+d));
        firstSize=d+int(star_mode);secondLo=secondHi=secondCross=secondFresh=secondDouble=0;
        walkLayer(s,1);
    }
}

int main(int argc,char** argv){
    try{
        if(argc>1&&!std::strcmp(argv[argc-1],"--star")){star_mode=true;--argc;}
        check(argc>=4&&argc<=5,"usage: catalogue graph max_count 0|1 [new binary output] [--star]");
        load(argv[1]);
        if(star_mode){check(n==13&&k==6&&m==27,"star parameters");m+=3;}
        maximum=std::strtoull(argv[2],nullptr,10);
        check(maximum>0,"positive limit required");
        check(!std::strcmp(argv[3],"0")||!std::strcmp(argv[3],"1"),"extension flag");
        extension_mode=argv[3][0]=='1';
        if(argc==5){
            if(FILE* existing=std::fopen(argv[4],"rb")){
                std::fclose(existing);
                throw std::runtime_error("output exists");
            }
            output=std::fopen(argv[4],"wb");check(output,"create output");
        }
        catalog();
        if(output)check(!std::ferror(output)&&!std::fclose(output),"close output");
        std::puts("d low high cross fresh double depth aut C sum_L");
        for(auto& item:spectrum){
            auto p=item.first;
            std::cout<<std::get<0>(p)<<' '<<std::get<1>(p)<<' '<<std::get<2>(p)<<' '
                     <<std::get<3>(p)<<' '<<std::get<4>(p)<<' '<<std::get<5>(p)<<' '
                     <<std::get<6>(p)<<' '<<std::get<7>(p)<<' '<<item.second.number<<' ';
            item.second.orders.emit();
        }
        std::cout<<(emitted==maximum?"LIMIT":"COMPLETE")<<" C "<<emitted
                 <<" prefixes "<<expanded<<" hot_states "<<attainable.size()<<std::endl;
        return 0;
    }catch(const std::exception& e){
        std::fprintf(stderr,"catalogue: %s\n",e.what());return 2;
    }
}
