// Enumerate actual unordered edge orbits under the input permutation.
// Count nonempty unions of disjoint orbits by inclusion-exclusion.
struct Cycle{
    int touched=0;
    vector<pair<int,int>> gates;
};
unordered_map<U,I> memo[root+1];
U terms=0,entries=0;
I fixed(int u,P perm){
    if(!u)return 1;
    U key=0;for(int i:perm)key=16*key+i;
    auto found=memo[u].find(key);if(found!=memo[u].end())return found->second;
    ++entries;
    vector<Cycle> choices;
    bool used[n][n]={};
    for(auto &a:e[u]){
        int i=a.i,j=a.j;
        if(used[i][j])continue;
        Cycle c;bool ok=true;
        do{
            assert(!used[i][j]&&lookup(u,i,j));used[i][j]=true;
            if(c.touched&((1<<i)|(1<<j)))ok=false;
            c.touched|=(1<<i)|(1<<j);
            c.gates.emplace_back(i,j);
            i=perm[i];j=perm[j];if(i>j)swap(i,j);
        }while(i!=a.i||j!=a.j);
        if(ok)choices.push_back(c);
    }
    I sum=0;
    auto expand=[&](auto &self,Cursor current,P action,int occupied,size_t start,int sign)->void{
        for(size_t k=start;k<choices.size();k++){
            auto &c=choices[k];if(occupied&c.touched)continue;
            Cursor next=current;P after=action;
            bool ok=true;
            for(auto g:c.gates){
                int i=g.first,j=g.second;
                if(!next.step(i,j)){ok=false;break;}
                if(after[i]>after[j])swap(after[i],after[j]);
            }
            if(!ok)continue;
            P child;
            for(int i=0;i<n;i++)child[next.p[i]]=next.p[after[i]];
            ++terms;
            sum=plus_checked(sum,sign*fixed(next.u,child));
            self(self,next,after,occupied|c.touched,k+1,-sign);
        }
    };
    expand(expand,Cursor{u,id},perm,0,0,1);
    assert(0<=sum&&(sum/base<high[u]||(sum/base==high[u]&&sum%base<=paths[u])));memo[u][key]=sum;return sum;
}
I average(Cursor start,int skip,bool exchange){
    P p=id;
    if(exchange)for(int i=0;i<3;i++)swap(p[i],p[i+3]);
    int fact[11]={1};
    for(int i=1;i<=10;i++)fact[i]=i*fact[i-1];
    I sum=0;int all=0,types=0,nonzero=0;
    int repeats[11]={};
    auto split=[&](auto &self,int at,int lo,int centralizer)->void{
        if(at==n){
            int size=fact[n-skip]/centralizer;all+=size;++types;
            P physical;
            for(int i=0;i<n;i++)physical[start.p[i]]=start.p[p[i]];
            I val=fixed(start.u,physical);nonzero+=val>0;sum=plus_checked(sum,times_checked(size,val));
        }
        for(int l=lo;at+l<=n;l++){
            for(int j=0;j<l;j++)p[at+j]=at+(j+1)%l;
            ++repeats[l];self(self,at+l,l,centralizer*l*repeats[l]);--repeats[l];
        }
    };
    split(split,skip,1,1);
    assert(all==fact[n-skip]&&sum%all==0);
    cout<<"types "<<types<<" nonzero "<<nonzero<<" weighted ";number(sum)<<" / "<<all<<" = ";number(sum/all)<<endl;
    return sum/all;
}
void classes(){
    Cursor start{root,id};
    I m=average(start,3,false),q=0,z=0;
    for(int second=0;second<2;second++){
        Cursor b=start;assert(b.sorter(3,second));cout<<"second "<<second<<" vertex "<<b.u<<endl;
        for(int third=0;third<2;third++){Cursor c=b;assert(!c.sorter(6,third));}
        I a=average(b,6,false),t=average(b,6,true);
        if(second)assert(a==q&&t==z);
        q=a;z=t;
    }
    cout<<"states "<<entries<<" terms "<<terms<<endl;
    assert(m==334956491&&q==10140&&!z);
    I s=2*(m-2*q)+q+(q+z);
    cout<<"unmarked ";number(s)<<" lower bound ";
    I bound=90103659+563149350-6615266+20184+153108432+s-2*(6165+125570)-(10931900-125570);
    number(bound)<<endl;
    assert(bound==1458589261);
}
