#include <unordered_map>
struct Nat{
    unsigned x[3]={};
    void add(const Nat& b){
        unsigned c=0;for(int j=0;j<3;j++){
            unsigned z=x[j]+b.x[j]+c;c=z>=1000000000;x[j]=z-c*1000000000;
        }
        need(!c,"mass");
    }
    void show()const{int j=2;while(j&&!x[j])--j;printf("%u",x[j]);while(j)printf("%09u",x[--j]);}
};
vector<unsigned> from,active;
using Spans=array<array<unsigned,n>,2>;
vector<Spans> span;
vector<Image> X;
vector<vector<Arc>> input;
vector<int> level,id;
vector<Nat> paths;
int budget;
int rec(int a,int d){
    need(d<=budget,"depth cap");
    if(id[a]>=0){need(level[a]==d,"level");return id[a];}
    need(level[a]<0,"cycle");level[a]=d;
    auto& row=input[a];need(row.empty()==(d==budget),"leaf level");
    for(auto& e:row)e.v=rec(e.v,d+1);
    int u=active.size();need(bool(u)==!row.empty(),"unique leaf");
    id[a]=u;
    E.insert(E.end(),row.begin(),row.end());from.push_back(E.size());active.push_back(0);
    Spans sp={};Nat ways;
    if(!u){for(auto& t:sp)t.fill(1);ways.x[0]=1;}
    for(const auto& e:row){
        ways.add(paths[e.v]);
        for(int i=0;i<n;i++)for(int q=0;q<2;q++){
            bool used=i==e.a||i==e.b;
            int j=used?(q?e.b:e.a):i;
            sp[q][i]|=span[e.v][q][e.p[j]]<<used;
        }
    }
    span.push_back(sp);paths.push_back(ways);
    return u;
}
void graph(const char* filename,const Net& tree){
    FILE* f=fopen(filename,"rb");need(f,"open");int n0,k,r;
    need(fscanf(f,"%d%d%d%d",&n0,&k,&budget,&r)==4&&n0==n&&k==6&&budget+tree.size()==30&&r>=0,"header");
    E.reserve(350000);
    int top=0;
    while(true){
        int u,v,a,b;int z=fscanf(f,"%d%d%d%d",&u,&v,&a,&b);
        if(z==EOF)break;
        need(z==4&&min(u,v)>=0&&max(u,v)<80000&&a>=0&&b>=0&&a<n&&b<n&&a!=b,"record");
        Perm p;int used=0;
        for(auto& x:p){int i;need(fscanf(f,"%d",&i)==1&&i>=0&&i<n,"column");x=i;used|=1<<i;}
        need(used==8191,"permutation");
        if(a>b){swap(p[a],p[b]);swap(a,b);}
        top=max(top,max(u,v));if(input.size()<=unsigned(top))input.resize(top+1);
        input[u].push_back({a,b,v,p});
    }
    need(feof(f)&&!ferror(f)&&!fclose(f)&&r<=top,"input");
    id.assign(top+1,-1);level=id;from.push_back(0);
    root=rec(r,0);need(root==top,"reachability");
    vector<vector<Arc>>().swap(input);
    vector<int> reached(root+1);X.resize(root+1);X[root]=image(tree);
    int rows[1716];
    for(int u=root;u>=0;--u){
        int size=X[u].list(rows);
        need(size&&((size==1)==(!u)),"reach");
        for(int i=1;i<size;i++)active[u]|=rows[i]^rows[0];
        bool seen[n][n]={};
        for(unsigned h=from[u];h<from[u+1];h++){
            const auto& e=E[h];int v=e.v,a=1<<e.a,b=1<<e.b;
            need(!seen[e.a][e.b],"duplicate");seen[e.a][e.b]=true;
            Image child;int flags=0;
            for(int i=0;i<size;i++){
                int y=rows[i];
                if((y&(a|b))==a){flags|=1;y^=a|b;}
                else if((y&(a|b))==b)flags|=2;
                child.mark(renameBits(y,e.p));
            }
            need(flags==3,"ineffective");
            if(!reached[v]){ reached[v]=1;
                X[v]=child;
            }
            need(X[v]==child,"bad merge");
        }
    }
    printf("GRAPH %d %u %d ",root+1,unsigned(E.size()),X[root].list(rows));paths[root].show();printf("\n");
}
