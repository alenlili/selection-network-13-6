// Extra optional check for pairs of zero and/or opposite original bits.
// Both cases use only the 11/5 profile table. Two zeros give 11/6 by duality.
struct PairAudit {
    using Tuple=array<uint16_t,12>;
    struct Hash {
        size_t operator()(const Tuple&t)const{
            U h=1;for(auto c:t)h=(h+c)*0x9e3779b9u;return h;
        }
    };
    unordered_set<Tuple,Hash> T[24];
    void read11(Tape&t,int d,const vector<int>&rows){
        need(d<23&&rows.size()>1,"11/5 depth");
        while(t.peek()!=0&&t.peek()!=255){
            int g=t.peek(),i=g/16,j=g%16;t.expect(g);
            need(i<j&&j<11,"11/5 gate");
            vector<int> w=rows;
            for(auto &x:w)if((x>>i&1)&&!(x>>j&1))x^=(1<<i)|(1<<j);
            sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());
            read11(t,d+1,w);
        }
        if(t.peek()==255){
            Tuple a={};a[0]=rows.size();
            for(U x:rows)while(x)++a[1+take(x)];
            sort(a.begin()+1,a.end());T[d].insert(a);
        }
        ++t.pos;
    }
    struct Batch{U pins[1716],lost[8],has[2][13];};
    static constexpr int groups=8;
    Batch info[31][groups];
    U flip[groups]={};
    long long eliminated=0;
    void init(){
        Tape t("../../l1/u11_5.tree",11,5,23);
        vector<int> start;
        for(int w=0;w<2048;++w)if(weight(w)==5)start.push_back(w);
        read11(t,0,start);t.end();
        T[23].insert({1,0,0,0,0,0,0,1,1,1,1,1});
        int num=0;for(auto &s:T)num+=s.size();
        need(num==66145,"wrong 11/5 profiles");
        // Every ordered opposite pair, plus every pair pinned to zero.
        int j=0;
        for(int a=0;a<13;++a)for(int b=0;b<13;++b)if(a!=b){
            int g=j/32;U bit=1u<<(j++%32);
            auto &q=info[0][g];q.lost[0]|=bit;
            for(int r=0;r<path[0].n;++r){
                int w=path[0].row[r];if(!(w>>a&1)&&(w>>b&1))q.pins[r]|=bit;
            }
        }
        for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){
            int g=j/32;U bit=1u<<(j++%32);flip[g]|=bit;
            auto &q=info[0][g];q.lost[0]|=bit;
            for(int r=0;r<path[0].n;++r){
                int w=path[0].row[r];if(!(w&((1<<a)|(1<<b))))q.pins[r]|=bit;
            }
        }
        for(auto &q:info[0])for(int r=0;r<path[0].n;++r)
            for(int i=0;i<N;++i)q.has[path[0].row[r]>>i&1][i]|=q.pins[r];
        cout<<"11/5 profiles "<<num<<" dual or opposite pins "<<j<<endl;
    }
    bool reject(int d,int a,int b){
        static int where[8192];
        Frame &p=path[d-1],&z=path[d];
        for(int k=0;k<z.n;++k)where[z.row[k]]=k;
        U seen[groups][4]={};
        for(int l=0;l<groups;++l)fill_n(info[d][l].pins,z.n,0u);
        for(int r=0;r<p.n;++r){
            int w=p.row[r],u=(w>>a&1)+2*(w>>b&1);
            if(u==1)w^=(1<<a)|(1<<b);
            int k=where[w];
            for(int l=0;l<groups;++l){
                U mask=info[d-1][l].pins[r];info[d][l].pins[k]|=mask;seen[l][u]|=mask;
            }
        }
        for(int l=0;l<groups;++l){
            Batch &s=info[d-1][l],&q=info[d][l];
            U keep=seen[l][1]&seen[l][2];
            if(s.lost[7]&~keep)return true;
            U watch=0;
            for(int k=0;k<=7;++k){
                q.lost[k]=(s.lost[k]&keep)|(k?(s.lost[k-1]&~keep):0);
                if(k>=4)watch|=q.lost[k];
            }
            memcpy(q.has,s.has,sizeof q.has);
            q.has[1][a]=seen[l][3];
            q.has[0][b]=seen[l][0];
            q.has[0][a]=seen[l][0]|seen[l][1]|seen[l][2];
            q.has[1][b]=seen[l][3]|seen[l][1]|seen[l][2];
            if(!watch)continue;
            U check=q.lost[7],near=0;
            for(int c=0;c<2;++c){
                U atLeast[5]={watch};
                for(U w=z.active;w;){
                    U fixed=~q.has[c][take(w)];
                    for(int k=4;k>0;--k)atLeast[k]|=fixed&atLeast[k-1];
                }
                for(int k=0;k<=3;++k){
                    if(q.lost[7-k]&atLeast[k+1])return true;
                    check|=q.lost[7-k]&atLeast[k];
                    if(k)near|=q.lost[6-k]&atLeast[k];
                }
            }
            U queries=check|near;
            while(queries){
                U bpin=1u<<take(queries);bool dual=bpin&flip[l];
                int removed=4;while(removed<7&&!(q.lost[removed]&bpin))++removed;
                int cnt[13]={},m=0;
                for(int r=0;r<z.n;++r)if(q.pins[r]&bpin){
                    ++m;for(U w=z.row[r];w;)++cnt[take(w)];
                }
                int f0=dual?2:1,f1=dual?0:1;
                Tuple f={};f[0]=m;int j=1;
                for(int h:cnt){
                    if(!h&&f0){--f0;continue;}
                    if(h==m&&f1){--f1;continue;}
                    if(j>11)throw runtime_error("missing constants");
                    f[j++]=dual?m-h:h;
                }
                sort(f.begin()+1,f.end());
                if(d-removed>23||!T[d-removed].count(f)){
                    if(check&bpin)return true;
                    // If a+t=6 and the optimal profile is absent we may spend
                    // at most t further uniform gates, each must drop t by one.
                    for(int e=0;e<2;++e){
                        U mask=0;
                        for(U w=z.active;w;){
                            int i=take(w);
                            if(cnt[i]==m*e)mask|=1u<<i;
                        }
                        if(weight(mask)+removed==6)z.force[e]|=mask;
                    }
                }
            }
        }
        return false;
    }
} duo;
