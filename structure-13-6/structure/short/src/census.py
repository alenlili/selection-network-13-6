"""Unmarked first-two-layer census at >=2 crosses, with both extreme lengths."""
from trim import Graph,wd,spec
from shapes import parse,tostr,all_shapes,lengths,signature
from burnside import CounterIE, edge_orbits,pair,multiplicity,partitions,permutation
from x3 import simulate,layers,tostr_ordered
from functools import lru_cache
from itertools import permutations
from math import factorial
from collections import Counter
import sys

I=tuple(range(13))
families={'x2p':3,'x2d':4,'x3':5}
def anchor(m,edges):
    # Return an oriented listing of the sources already fixed by the graph.
    arrows={ (a//2,b//2) if a%2==0 else (b//2,a//2)
             for a,b in edges if b<2*m and (a^b)&1 }
    if len(arrows)<2:return
    if len(arrows)>3:return
    starts=sorted(a for a,b in arrows if a not in {j for i,j in arrows})
    succ=dict(arrows)
    comps=[]
    for s in starts:
        p=[s]
        while p[-1] in succ:p.append(succ[p[-1]])
        comps.append(p)
    if sum(len(x)-1 for x in comps)!=len(arrows):return
    key=tuple(sorted(map(len,comps)))
    kind={(3,):'x2p',(2,2):'x2d',(2,3):'x3'}.get(key)
    if not kind:return
    head=sum(sorted(comps,key=lambda p:(-len(p),p)),[])
    order=head+[i for i in range(m)if i not in head]
    remap=[2*order.index(i//2)+i%2 if i<2*m else i for i in I]
    S=tuple(sorted(pair(remap[i],remap[j])for i,j in edges))
    return kind,S

def stabilizers(m,S):
    # Sources map to sources. Unused leaves are added by cycle type later.
    gates=set(S);cross_raw={a:b for a,b in S if b>=2*m}
    for order in permutations(range(m)):
        src=[2*order[i//2]+i%2 if i<2*m else i for i in I]
        for x,y in cross_raw.items():
            if src[x] not in cross_raw:break
            src[y]=cross_raw[src[x]]
        else:
            out=src[:]
            for a,b in S:
                a1,b1=pair(src[a],src[b])
                if (a1,b1) not in gates:break
                out[a],out[b]=a1,b1
            else:
                assert sorted(out)==list(I)
                yield tuple(out)

def physical_edge(g,u,ix,i,j):
    # The labels i<j designate low and high in the actual circuit.
    arc=g.edges[u].get(pair(ix[i],ix[j]))
    if arc is None:return None
    v,a,b,p=arc
    ids=[p[z]for z in ix]
    ids[i],ids[j]=p[a],p[b]
    return v,tuple(ids)

def initial(g,kind,m,S):
    h=families[kind]
    seed=parse(spec[kind][0])[h:]
    assert set(seed)<=set(S)
    u,ix=g.root,I
    for a,b in tuple((2*i,2*i+1)for i in range(h,m))+tuple(e for e in S if e not in seed):
        move=physical_edge(g,u,ix,a,b)
        if move is None:return None
        u,ix=move
    # tags encode depth+1, zero when no path, low and high in separate nibbles.
    raw=[17]*13
    for i,j in tuple((2*k,2*k+1)for k in range(m))+S:
        raw[i],raw[j]=1+max(raw[i]&15,raw[j]&15),16+max(raw[i]&240,raw[j]&240)
        # Correct empty poles on same-polarity source comparisons.
        if raw[i]==1:raw[i]=0
        if raw[j]==16:raw[j]=0
    mark=[0]*14
    old=set(ix)
    for i in I:mark[ix[i]]=raw[i]
    for a,b in S:old-={ix[a],ix[b]}
    free=[i for i in range(2*m,13) if ix[i] in old]
    assert set(g.active[u])==set(I)
    return u,ix,bytes(mark),frozenset(old),free

def update(mark,a,b,p,active):
    # A length-three path still mixed forces length four by optimality.
    f=mark[13]
    lo=max(mark[a]&15,mark[b]&15)
    hi=max(mark[a]>>4,mark[b]>>4)
    if lo==3 and p[a] in active:f|=2
    if hi==3 and p[b] in active:f|=1
    mask=(0 if f&1 else 240)|(0 if f&2 else 15)
    out=[0]*13
    for j in I:
        if p[j] in active:out[p[j]]=mark[j]&mask
    out[p[a]]=lo+1 if lo and not f&2 and p[a] in active else 0
    out[p[b]]=(hi+1)*16 if hi and not f&1 and p[b] in active else 0
    return bytes(out+[f])

class Marked:
    """The counter of classes/burnside.py, extending the state by path marks."""
    def __init__(self,g):
        self.g=g
        self.fixed=lru_cache(maxsize=100000)(self._fixed)
        self.active={v:frozenset(a)for v,a in g.active.items()}
    def terms(self,u,sigma,mark,cold=None):
        g=self.g
        adj=g.edges[u]
        if cold is not None:adj={e:v for e,v in adj.items()if set(e)<=cold}
        orbits=edge_orbits(adj,sigma)
        def visit(start,used,node,idx,action,state,sign):
            for pos in range(start,len(orbits)):
                bits,orb=orbits[pos]
                if bits&used:continue
                ix,v,w=idx,node,state
                phi=list(action)
                touched=[]
                for i,j in orb:
                    arc=g.edges[v].get(pair(ix[i],ix[j]))
                    if not arc:break
                    v,a,b,p=arc
                    w=update(w,a,b,p,self.active[v])
                    touched.append((i,j)if ix[i]==a else (j,i))
                    ix=tuple(p[z]for z in ix)
                else:
                    for (a,b),(c,d) in zip(touched,touched[1:]+touched[:1]):
                        phi[a],phi[b]=c,d
                    tau=list(I)
                    for z in I:
                        if ix[z]in self.active[v]:tau[ix[z]]=ix[phi[z]]
                    assert sorted(tau)==list(I) and all(w[j]==w[tau[j]]for j in I)
                    yield v,tuple(tau),w,sign
                    yield from visit(pos+1,used|bits,v,ix,phi,w,-sign)
        yield from visit(0,0,u,I,sigma,mark,1)
    def _fixed(self,u,sigma,mark):
        if u==0:return tuple(int(mark[-1]==j) for j in range(4))
        answer=[0]*4
        for v,p,w,sg in self.terms(u,sigma,mark):
            vals=self.fixed(v,p,w)
            for j in range(4):answer[j]+=sg*vals[j]
        assert min(answer)>=0
        return tuple(answer)
    def exclude(self,u,sigma,mark,cold):
        answer=list(self.fixed(u,sigma,mark))
        for v,p,w,sg in self.terms(u,sigma,mark,cold):
            vals=self.fixed(v,p,w)
            for j in range(4):answer[j]-=sg*vals[j]
        assert min(answer)>=0
        return tuple(answer)
    def classify(self,m,S,info):
        u,ix,mark,cold,free=info
        total=[0]*4
        group=list(stabilizers(m,S))
        assert group
        for z in group:
            for cycle in partitions(len(free)):
                phi=list(z)
                for i,j in enumerate(permutation(cycle)):phi[free[i]]=free[j]
                tau=list(I)
                for i in I:tau[ix[i]]=ix[phi[i]]
                assert all(mark[j]==mark[tau[j]]for j in I)
                seq=self.exclude(u,tuple(tau),mark,cold)
                for j in range(4):total[j]+=multiplicity(cycle)*seq[j]
        den=len(group)*factorial(len(free))
        assert not any(x%den for x in total)
        return tuple(x//den for x in total)
    def witness(self,m,S,info,target):
        g=self.g
        u,ix,mark,cold,free=info
        out=[(2*i,2*i+1)for i in range(m)]+list(S)
        while u:
            for i,j in g.edges[u]:
                if i in cold and j in cold:continue
                a,b=pair(ix.index(i),ix.index(j))
                v,ix2=physical_edge(g,u,ix,a,b)
                _,x,y,p=g.edges[u][i,j]
                q=update(mark,x,y,p,self.active[v])
                old=frozenset(p[k] for k in cold if k not in (x,y))
                if self.exclude(v,I,q,old)[target]:
                    u,ix,mark,cold=v,ix2,q,old
                    out.append((a,b))
                    break
            else:raise AssertionError('witness reconstruction')
        assert layers(out)[1]==S and len(layers(out)[0])==m and len(out)==30
        assert lengths(out)==(3+target//2,3+target%2)
        simulate(out)
        return tostr_ordered(out)

def census(kind):
    g=Graph(wd/'handoff'/(kind+'.graph'))
    c=Marked(g)
    total=[0]*4
    bywidth=Counter()
    counts=Counter()
    for m in range(families[kind],7):
        for text,descr in all_shapes(m):
            if 'c00' in descr.split('+'):continue
            key=anchor(m,parse(text))
            if not key or key[0]!=kind:continue
            S=key[1]
            info=initial(g,kind,m,S)
            if not info:continue
            nums=c.classify(m,S,info)
            if not sum(nums):continue
            print('shape',kind,m,tostr(S),*nums,descr,flush=True)
            for j,a in enumerate(nums):
                if a:print('witness',kind,m,tostr(S),j,c.witness(m,S,info,j),flush=True)
                total[j]+=a
            counts[m]+=1
            bywidth[m]+=sum(nums)
    print('total',kind,sum(total),*total,sorted(counts.items()),sorted(bywidth.items()),c.fixed.cache_info(),flush=True)
    assert sum(total)=={'x2d':2057396,'x2p':5587228,'x3':585}[kind]
if __name__=='__main__':
    for k in sys.argv[1:]:census(k)
