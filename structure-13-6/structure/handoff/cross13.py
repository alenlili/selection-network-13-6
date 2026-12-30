"""Cross-check of the marked-cone table via the independent 13-wire live graph."""
from collections import defaultdict,Counter
from functools import cache
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
def require(x, msg):
    if not x: raise ValueError(msg)
def read(path):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == 'f5d06c9995eeb6e5bf551daaf50bca80ad336b8806fe3ea845c6d08bfe56ad0b', 'graph version')
    data = iter(raw.splitlines())
    n,k,m,r = map(int,next(data).split())
    require((n,k,m,r)==(13,6,27,1926),'header')
    G = [{} for _ in range(r+1)]
    for row in data:
        u,v,i,j,*p=map(int,row.split())
        require(v<u and i<j and sorted(p)==list(range(13)),'edge')
        require((i,j) not in G[u],'repeated edge')
        G[u][i,j] = (v,tuple(p))
    require(sum(map(len,G))==8482,'edge count')
    return G
def mask(s): return sum(1<<i for i in s)
def mv(x,p):return mask(v for j,v in enumerate(p) if x>>j&1)
def iv(x,p):return mask(j for j,v in enumerate(p) if x>>v&1)

def head(m,h):
    return (tuple((i,i+1) for i in range(0,2*m,2))+((0,2),(1,3))+
            tuple((4+i,6+i) for i in (0,1) if h&(1<<i)))
def orbit(m,h,S):
    counts = [len(set(S)&{i,i+1}) for i in range(0,2*m,2)]
    blocks=[tuple(sorted(counts[:2])),tuple(sorted(counts[2:4]))]
    if h==3:blocks.sort()
    return tuple(blocks)+(tuple(sorted(counts[4:])),sum(i>=2*m for i in S))
def initial(G,m,h,S):
    u=len(G)-1
    lab=[0]*13
    rest=tuple(i for i in range(12) if i not in S)
    for j,i in enumerate(S+rest,1):lab[i]=j
    early=head(m,h)
    for x,y in early:
        a,b=sorted((lab[x],lab[y]))
        if (a,b) not in G[u]: return None
        u,p=G[u][a,b]
        lab=[p[t] for t in lab];lab[x]=p[a];lab[y]=p[b]
    return u,tuple(lab),mask(lab[i] for g in early[m:] for i in g)
def active_gate(q,act):
    a,b=q
    return act&(1<<a|1<<b)
def engine(G):
    @cache
    def after(u,act):
        if u==0:return ()
        for (a,b),(v,p) in G[u].items():
            if not active_gate((a,b),act):continue
            res=after(v,mv(act|1<<a|1<<b,p))
            if res is not None:return ((a,b,p),)+res
        return None
    @cache
    def before(u,act,c):
        ans={}
        for (a,b),(v,p) in G[u].items():
            z=(a,b,p)
            if c in (a,b):
                q=a^b^c
                nxt=act
                if act>>q&1:nxt=(act^(1<<q))|(1<<b)
                res=after(v,mv(nxt,p))
                if res is not None:ans[1<<q,0,0]=(z,)+res
            elif active_gate((a,b),act):
                du=before(v,mv(act|1<<a|1<<b,p),p[c])
                for (mask0,g,t),res in du.items():
                    x=iv(mask0,p)
                    if x&(1<<a|1<<b):x|=1<<a|1<<b;g+=1
                    ans[x,g,t+1]=(z,)+res
        return ans
    return before,after
def recover(S,early,lab,path):
    ans=[(12,i) for i in S]+list(early)
    for a,b,p in path:
        i,j=lab.index(a),lab.index(b)
        if j==12:i,j=j,i
        ans.append((i,j))
        lab=[p[x] for x in lab];lab[i]=p[a];lab[j]=p[b]
    return tuple(ans)
def sweep(G):
    before,after=engine(G)
    net={};summary={};freq=Counter()
    for m,h in ((4,1),(4,2),(4,3),(5,1),(5,2),(5,3),(6,3)):
        early=head(m,h)
        cand={}
        for S in combinations(range(12),3):
            key=orbit(m,h,S)
            case=cand.setdefault(key,S)
            result=initial(G,m,h,S)
            stats=set();times=0;slots=0
            if result is not None:
                u,lab,act=result
                for (bits,g,t),path in before(u,act,lab[12]).items():
                    x=iv(bits,lab)
                    times|=1<<(t+len(early))
                    slots|=4096 if g else x
                    for i,j in reversed(early):
                        if x&(1<<i|1<<j):x|=1<<i|1<<j;g+=1
                    stats.add((x,g))
                    if case==S:
                        entry=(m,h,S,x,g)
                        if entry not in net:net[entry]=recover(S,early,lab,path)
            freq[m,h,bool(times)]+=1
            if S==case:summary[m,h,S]=stats,times,slots
            else:
                expected=summary[m,h,case]
                eq=lambda U,B:{(x.bit_count(),(x&mask(B)).bit_count(),g) for x,g in U}
                require(times==expected[1] and eq(stats,S)==eq(expected[0],case),'orbit disagreement')
        print('head',m,h,'good',freq[m,h,True],'of',sum(freq[m,h,b] for b in (False,True)),'orbits',len(cand))
    print('cache',before.cache_info(),after.cache_info())
    return summary,net
def parse_table(path):
    stat=defaultdict(set);table={}
    for line in path.read_text().splitlines():
        t=line.split()
        if not t or t[0] not in ('case','cone'):continue
        m,h=int(t[1]),int(t[2]);S=tuple(int(i,16) for i in t[3])
        if t[0]=='cone':
            x=int(t[4],16)
            require(x.bit_count()==int(t[5]) and (x&mask(S)).bit_count()==int(t[6]),'support')
            stat[m,h,S].update((x,g) for g in range(27) if int(t[7],16)>>g&1)
        else:table[m,h,S]=(stat[m,h,S],int(t[-2],16),int(t[-1],16))
    return table
def compact(S):return ''.join(f'{i:x}' for i in S)
def line(entry,n):
    m,h,S,x,g=entry
    return f'{m} {h} {compact(S)} {x:03x} {g} '+' '.join(f'{i}:{j}' for i,j in n)+'\n'
if __name__=='__main__':
    summary,net=sweep(read(BASE.parent/'chains/low.graph'))
    expected=parse_table(Path(sys.argv[1]))
    require(len(summary)==107 and len(expected)==107,'case count')
    for k in summary:require(summary[k]==expected[k],(k,summary[k],expected[k]))
    print('Confirmed',len(summary),'orbits',len(net),'cone cases')
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open('w',encoding='ascii',newline='\n') as f:
            for entry,q in sorted(net.items()):f.write(line(entry,q))
