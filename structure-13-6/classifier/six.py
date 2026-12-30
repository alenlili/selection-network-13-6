"""An auxiliary, search-independent contraction to at most six wires."""
from functools import cache
from itertools import combinations
from pathlib import Path
from argparse import ArgumentParser
import sys
from fields import normalized, Slots, check, require, read, show, U
from paths import lengths
from codec import splice, ALL, graph
from circuits import canonical, decode
from burnside import Graph, CounterIE
from indexer import Index, generate

# All children and all single uniform-comparison reversals are determined
# by a local contraction. The loose state set is a syntactic superset.
ALLOWED={(n,k,m) for n in range(6,14) for k in range(1,n) for m in range(n-1,31)}
def contract(n,k,g):
    dead=check(n,k,g)
    if dead:return splice(n,k,g,(U,dead[0]),ALLOWED)
    if n==6:
        require((k in (1,5) and len(g)==5) or (k==3 and len(g)<=10),'kernel bound')
        return None
    v=lengths(n,g)
    if min(k,n-k)==1:
        e=int(k!=1); h=1
        require(len(g)==n-1,'extremal tree')
    elif n==7 and k in (3,4):
        e=int(k==4);h=2
    else:
        h=3
        if 2*k+2<=n:e=1
        elif 2*(n-k)+2<=n:e=0
        else:e=int(max(v[0])<3)
    l=max(v[e])
    require(l>=h,'required path')
    return splice(n,k,g,(e,v[e].index(l)),ALLOWED)


def peel6(g):
    n,k=13,6
    require(len(g)==30 and not check(n,k,g),'top')
    g=normalized(n,g)
    ops=[]
    while True:
        a=contract(n,k,g)
        if a is None:return k,g,tuple(reversed(ops))
        s,g,op=a
        n,k,m=s
        require(n>=6 and k>=1 and k<n,'contraction')
        ops.append(op)


def rebuild6(k,g,ops):
    n=6
    require(type(k) is int and k in (1,3,5) and 5<=len(g)<=10 and
            not check(6,k,g) and normalized(n,g)==g and contract(n,k,g) is None,'not a canonical base')
    for e,v in ops:
        require(type(e) is int and e in (0,1,U) and type(v) in (list,tuple)
                and len(v)>0 and all(type(z) is int for z in v),'step syntax')
        total=len(g)+(1 if e==U else len(v))
        require((n+(e!=U),k+(e==1),total) in ALLOWED,'step range')
        x=Slots(n,k,g,e).build(v)
        q,b=(n,k) if e==U else (n+1,k+e)
        x=normalized(q,x)
        require(contract(q,b,x)==((n,k,len(g)),g,(e,tuple(v))),'noncanonical step')
        n,k,g=q,b,x
    require((n,k,len(g))==(13,6,30) and not check(n,k,g),'final state')
    return g


def build(k,m,path):
    n=6
    start=tuple(z for z in range(64) if z.bit_count()==k)
    arcs=[]
    def ordered(z):
        c=[sum(x>>j&1 for x in z) for j in range(n)]
        o=sorted(range(n),key=c.__getitem__)
        p=tuple(o.index(j) for j in range(n))
        return tuple(sorted(sum(1<<p[j] for j in range(n) if x>>j&1) for x in z)),p
    @cache
    def dfs(a,r):
        if r==0:return 0 if len(a)==1 else -1
        if len(a)>2**r or len(a)==1:return -1
        row=[]
        for i,j in combinations(range(6),2):
            b,t=1<<i,1<<j
            flags={x&(b|t) for x in a}
            if b not in flags or t not in flags:continue
            z,p=ordered({x^(b|t) if x&(b|t)==b else x for x in a})
            v=dfs(z,r-1)
            if v>=0:row.append((v,i,j,*p))
        if not row:return -1
        arcs.append(row)
        return len(arcs)
    root=dfs(start,m)
    if root<0:return 0
    with path.open('w',encoding='ascii',newline='\n') as f:
        print(n,k,m,root,file=f)
        for i,row in enumerate(arcs,1):
            for e in row:print(i,*e,file=f)
    g=Graph(path)
    g.check_images()
    obj=Index(g)
    require(sum(CounterIE(g).count()[0])==obj.total,'class count')
    for i in (0,obj.total//2,obj.total-1):
        net=decode(6,obj.unrank(i))
        require(not check(6,k,net) and canonical(6,net)[0]==obj.unrank(i),'roundtrip')
    return obj.total

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--catalogue',type=Path)
    a=p.parse_args()
    if a.catalogue:
        for k,m in [(1,5),(5,5)]+[(3,i) for i in range(5,11)]:
            print(k,m,build(k,m,a.catalogue/f'six{k}-{m}.graph'),flush=True)
        return
    for s in sys.stdin:
        g=read(s)
        k,h,ops=peel6(g)
        require(rebuild6(k,h,ops)==normalized(13,g),'roundtrip')
        print(k,len(h),show(h),ops)
if __name__=='__main__':main()
