"""Independent enumeration of source/second-layer heads as matchings, no component codes."""
from itertools import permutations,combinations
from collections import Counter
from pathlib import Path
from functools import cache
import sys
sys.path.insert(0,str(Path('..').resolve()))
from local_audit import check,check_net

base=Path('../../structure/short/handoff')
seeds={'x2p':(3,((0,3),(2,5))),'x2d':(4,((0,3),(4,7))),'x3':(5,((0,3),(2,5),(6,9)))}
I=tuple(range(13))
def parse(s):return tuple((int(i,16),int(j,16)) for i,j in zip(s[::2],s[1::2]))
def string(t):return ''.join(f'{i:x}{j:x}' for i,j in t)
def pair(i,j):return (i,j) if i<j else (j,i)
@cache
def sym(m):
    return [tuple(2*r[i//2]+i%2 if i<2*m else 2*m for i in I) for r in permutations(range(m))]
def perm(S,p):
    return tuple(sorted(pair(p[i],p[j]) for i,j in S))
def key(m,S):
    return m,min(perm(S,p) for p in sym(m))
def shapes(m):
    # A fresh endpoint is denoted by 2m, without identifying its input
    # with any other occurrence of this sentinel.
    bound=2*m
    stack=[()];seen=set()
    while stack:
        S=stack.pop()
        if S:yield S
        fresh=13-bound-sum(y==bound for x,y in S)
        avail=set(range(bound))-{v for p in S for v in p}
        for a,b in combinations(sorted(avail)+([bound] if fresh else []),2):
            if a//2==b//2:continue
            T=tuple(sorted(S+((a,b),)))
            if T in seen:continue
            orb={perm(T,p) for p in sym(m)}
            seen.update(orb)
            stack.append(min(orb))

def crossed(m,S):
    return {(i//2,j//2) if i%2==0 else (j//2,i//2) for i,j in S if j<2*m and (i^j)&1}
def oldbug(m,S,E):
    # A longer component has normalized cycle code beginning 00 iff its
    # undirected source cycle has an unlike-sign edge.
    adj=[[] for _ in range(m)]
    for i,j in S:
        if j<2*m:
            adj[i//2].append(j//2);adj[j//2].append(i//2)
    for a,b in E:
        comp={a}
        for _ in range(m):comp.update([v for u in comp for v in adj[u]])
        if all(len(adj[u])==2 for u in comp):return True
    return False
def canonical_anchor(m,S,E):
    if len(E) not in (2,3):return
    for kind,(h,init) in seeds.items():
        if len(E)!=len(init) or h>m:continue
        want=crossed(m,init)
        for p in sym(m):
            if {(p[2*i]//2,p[2*j]//2) for i,j in E}==want:
                r=2*m;out=[]
                for i,j in perm(S,p):
                    if j==2*m:j=r;r+=1
                    out.append((i,j))
                return kind,tuple(out)
def load(kind):
    with (base/(kind+'.graph')).open() as f:
        n,k,d,r=map(int,next(f).split())
        G=[{} for _ in range(r+1)]
        for line in f:
            u,v,i,j,*p=map(int,line.split())
            G[u][i,j]=v,p
        return G
def group(m,S):
    # Complete permutations on source gates and raw inputs. Compute action
    # on boundary ports by sorting each moved edge's two output labels.
    for p in sym(m):
        for tail in permutations(range(2*m,13)):
            pre=p[:2*m]+tail
            if perm(S,pre)!=S:continue
            post=list(pre)
            for a,b in S:post[a],post[b]=pair(pre[a],pre[b])
            yield post
def seed(kind,m,S,G):
    h,A=seeds[kind]
    u=len(G)-1;idx=list(I)
    for a,b in tuple((i,i+1) for i in range(2*h,2*m,2))+tuple(e for e in S if e not in A):
        x,y=pair(idx[a],idx[b])
        if (x,y) not in G[u]:return
        u,p=G[u][x,y];idx=[p[i] for i in idx]
        idx[a]=p[x];idx[b]=p[y]
    return u,idx

def counts():
    report={};witness=set()
    for row in (base/'census.txt').read_text().splitlines():
        t=row.split()
        if t[0] not in ('shape','witness'):continue
        m=int(t[2]);S=parse(t[3]);K=key(m,S)
        if t[0]=='shape':
            check(K not in report,'double counted')
            report[K]=(t[1],tuple(map(int,t[4:8])),t[3])
        else:
            check(report[K][0]==t[1] and report[K][2]==t[3])
            seq=parse(t[5]);L=[0]*13;head=[[],[]]
            for i,j in seq:
                level=1+max(L[i],L[j]);L[i]=L[j]=level
                if level<=2:head[level-1].append((i,j))
            check(head[0]==[(i,i+1) for i in range(0,2*m,2)] and sorted(head[1])==list(S))
            check_net(seq)
            lengths=[]
            for e in (0,1):
                best=0
                for i in I:
                    n=0
                    for g in seq:
                        if i in g:i=g[e];n+=1
                    best=max(best,n)
                lengths.append(best)
            state=2*(lengths[0]-3)+lengths[1]-3
            check(state==int(t[4]) and all(3<=v<=4 for v in lengths))
            check((K,state) not in witness)
            witness.add((K,state))
    check(witness=={(K,j) for K,(_,hist,_) in report.items() for j,v in enumerate(hist) if v})
    print('distinct reported shapes',len(report),'verified witnesses',len(witness))
    return report

def run():
    report=counts();todo=Counter();allold=Counter()
    table={}
    for line in (base/'shapes.tsv').read_text().splitlines()[1:]:
        name,m,t,num,desc=line.split()
        K=key(int(m),parse(t))
        check(K not in table)
        table[K]=int(num),desc
    print('shape table',len(table))
    graphs={k:load(k) for k in seeds}
    stats=Counter();wrong=[];seen=set()
    import io
    with io.StringIO() as stream:
        for m in range(3,7):
            row=Counter()
            for S in shapes(m):
                row['all']+=1
                E=crossed(m,S)
                K=(m,S)
                n,desc=table.pop(K)
                check(len(E)==n)
                row['cross'+str(min(2,n))]+=1
                bad=any((b,a) in E for a,b in E)
                check(bad==('c00' in desc.split('+')))
                if bad:continue
                check(oldbug(m,S,E)==('c00' in desc))
                row['noK']+=1
                if oldbug(m,S,E):
                    row['false_drop']+=1
                    row['wrong'+str(min(2,n))]+=1
                    if K in report:wrong.append(report[K])
                else:row['old']+=1
                if len(E)<2:continue
                row['atleast2']+=1
                anchored=canonical_anchor(m,S,E)
                if not anchored:continue
                kind,T=anchored
                check(set(seeds[kind][1])<=set(T) and key(m,T)==K)
                todo[kind]+=1
                start=seed(kind,m,T,graphs[kind])
                if not start:continue
                u,idx=start
                G=list(group(m,T))
                stats[kind]+=1
                label=report[K][2] if K in report else '-'
                if K in report:
                    check(report[K][0]==kind);seen.add(K)
                print(kind,m,string(T),label,u,*idx,len(G),file=stream)
                for p in G:print(*p,file=stream)
            print('width',m,dict(row),flush=True);allold.update(row)
        check(stream.getvalue().splitlines()==Path('seeds.txt').read_text('ascii').splitlines(),'seeds')
    check(not table and seen==set(report),'missed reported head')
    print('union',dict(allold),'anchored',dict(todo),'positive partial prefix',dict(stats))
    print('old bug hit',wrong,'classes',sum(sum(h) for k,h,v in wrong))
    check(allold['noK']==1984 and allold['old']==1797)
    check([allold['cross'+str(n)] for n in range(3)]==[555,665,979])
if __name__=='__main__':run()
