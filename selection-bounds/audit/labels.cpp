// Differential tests of the new forbidden encounters. Build actual reduced
// sequences, then follow one origin at a time, keeping its source status.
#include <random>
#include <numeric>
#include <utility>
#define main original_solver_main
#include "../src/separate.cpp"
#undef main
#ifdef NDEBUG
#error Assertions required
#endif
using Gate=pair<int,int>;
using Seq=vector<Gate>;
struct Projection{
    int location[N],lo[N],hi[N];
    bool fromSource[N]={},used[N]={},bad=false;
    int erased=0;
    Projection(const Seq& seq,int hole){
        iota(location,location+N,0);
        iota(lo,lo+N,0);iota(hi,hi+N,0);
        Seq reduced;
        for(auto g:seq){
            int a=location[g.first],b=location[g.second];
            if(a==hole||b==hole){
                ++erased;if(b==hole)swap(location[g.first],location[g.second]);
            }else reduced.emplace_back(a,b);
        }
        for(auto g:reduced){
            int a=g.first,b=g.second;
            bad|=encounter(a,b);
            if(!used[a]&&!used[b])fromSource[a]=fromSource[b]=true;
            used[a]=used[b]=true;
            for(int r=0;r<N;r++){
                if(lo[r]==b)lo[r]=a;
                if(hi[r]==a)hi[r]=b;
            }
        }
    }
    bool encounter(int a,int b)const{
        bool al=false,ah=false,bl=false,bh=false,asl=false,ash=false,bsl=false,bsh=false;
        for(int r=0;r<N;r++){
            if(lo[r]==a){al=true;asl|=fromSource[r];}
            if(lo[r]==b){bl=true;bsl|=fromSource[r];}
            if(hi[r]==a){ah=true;ash|=fromSource[r];}
            if(hi[r]==b){bh=true;bsh|=fromSource[r];}
        }
        return (asl&&bh)||(al&&bsh)||(bsl&&ah)||(bl&&ash);
    }
};
int main(){
    mt19937 rng(631);
    int accepted=0,rejected=0,trigger=0,early=0;
    for(int run=0;run<3000;run++){
        pass=run%2?1:3;Lineage state{};state.start();Seq seq;
        for(int d=0;d<36;d++){
            int a=rng()%N,b=rng()%N;
            if(a==b)b=(a+1)%N;
            if(b<a)swap(a,b);
            bool stop=false; int must=0;
            for(int x=0;x<(pass==1?N:N+1);x++){
                Projection q(seq,x);
                int i=q.location[a],j=q.location[b];
                if(i!=x&&j!=x&&(x==N||q.erased>=3)&&q.encounter(i,j))stop=true;
            }
            assert(stop==state.contact(a,b));early+=stop;
            seq.emplace_back(a,b);
            bool fail=false;
            // Use mixed columns even on syntactically redundant traces.
            F[0].force[0]=0;F[0].mixed=(1<<N)-1;
            for(int x=0;x<(pass==1?N:N+1);x++){
                Projection q(seq,x);
                if(q.bad){
                    if(x==N||q.erased>=2)fail=true;
                    if(q.erased==1)must|=1<<(find(q.location,q.location+N,x)-q.location);
                }
            }
            bool ok=state.change(a,b,F[0]);
            assert(ok==!fail);
            if(!ok){++rejected;break;}
            ++accepted;assert(F[0].force[0]==must);
            if(must)++trigger;
        }
    }
    cout<<"accepted "<<accepted<<" rejected "<<rejected<<" obligations "<<trigger<<" early "<<early<<endl;
}
