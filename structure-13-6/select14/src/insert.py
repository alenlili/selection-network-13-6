"""Order-free insertion into a 13-input optimal unordered 6-selector.

Line syntax "i:j" sends min to i. Slot 0..12 is the corresponding primary
input. Slot 13+2*t+e is output e (0=min, 1=max) of zero-based gate t.
"""
from functools import cache
from pathlib import Path
from itertools import permutations, product
from collections import Counter
from argparse import ArgumentParser

def parse(text):
    return tuple(tuple(map(int, v.split(':'))) for v in text.split())
def encode(g):
    return ' '.join(f'{a}:{b}' for a,b in g)
@cache
def layer(n,k):
    words=[r for r in range(1<<n) if r.bit_count()==k]
    return tuple(sum(1<<t for t,r in enumerate(words) if r>>j&1)
                 for j in range(n)), (1<<len(words))-1

def verify(n,k,g):
    x,mask=layer(n,k)
    x=list(x)
    for a,b in g:
        if not (0<=a<n and 0<=b<n and a!=b):
            raise ValueError((a,b))
        if not x[a]&~x[b] or not x[b]&~x[a]:
            raise ValueError('redundant gate')
        x[a],x[b]=x[a]&x[b],x[a]|x[b]
    if any(v not in (0,mask) for v in x) or x.count(mask)!=k:
        raise ValueError('selection failed')
    return tuple(i for i in range(n) if x[i])

def contraction(n,g,i):
    """Remove the descending path of input i, renaming by surviving input."""
    slots=list(range(n))
    slots[i]=None
    for j in range(i+1,n):
        slots[j]-=1
    base=[]
    contacts=[]
    live=list(range(n-1))
    for a,b in g:
        u,v=slots[a],slots[b]
        if u is None or v is None:
            other=v if u is None else u
            contacts.append(live[other])
            slots[a]=None
            slots[b]=other
        else:
            t=(n-1)+2*len(base)
            live[u],live[v]=t,t+1
            base.append((u,v))
    return tuple(base),tuple(contacts)

def structure(n,g):
    live=list(range(n))
    src=list(range(n))
    anc=[0]*n
    deps=[]
    for a,b in g:
        p,q=live[a],live[b]
        deps.append((p,q))
        m=anc[p]|anc[q]|(1<<p)|(1<<q)
        anc.extend((m,m))
        live[a],live[b]=len(src),len(src)+1
        src.extend((a,b))
    return deps,anc,src,live

class Slots:
    def __init__(self,g,n=13,k=6):
        self.n=n
        self.g=g
        self.k=k
        self.out=verify(n,k,g)
        deps,anc,src,live=structure(n,g)
        self.deps=deps
        self.anc=anc
        self.line=src
        x,mask=layer(n,k-1)
        self.mask=mask
        val=list(x)
        for p,q in deps:
            val.extend((val[p]&val[q],val[p]|val[q]))
        self.val=val
        fail=[0]*len(src)
        for i,e in enumerate(live):
            if i not in self.out:
                fail[e]=mask
        for t in reversed(range(len(g))):
            p,q=deps[t]
            lo,hi=fail[n+2*t:n+2*t+2]
            fail[p]=~val[p]&((val[q]&lo)|(~val[q]&hi))
            fail[q]=~val[q]&((val[p]&lo)|(~val[p]&hi))
        self.fail=fail
        assert not any(fail[:n])
    def candidates(self):
        val,fail,anc=self.val,self.fail,self.anc
        ids=range(len(val))
        problem=[v|f for v,f in zip(val,fail)]
        for a in ids:
            if fail[a]:
                continue
            taboo=anc[a]|(1<<a)
            for b in ids:
                if taboo>>b&1 or fail[b]&val[a]:
                    continue
                earlier=taboo|anc[b]|(1<<b)
                remain=val[a]&val[b]
                for c in ids:
                    if not (problem[c]&remain or earlier>>c&1):
                        yield (a,b,c)
    def lift(self,marks):
        done=set()
        net=[]
        def make(t):
            if t in done:
                return
            for e in self.deps[t]:
                if e>=self.n:
                    make((e-self.n)//2)
            done.add(t)
            net.append(self.g[t])
        for e in marks:
            if e>=self.n:
                make((e-self.n)//2)
            net.append((self.n,self.line[e]))
        for t in range(len(self.g)):
            make(t)
        return tuple(net)

def canonical(n,g):
    """Complete layered DAG invariant, using downstream colors to order roots."""
    deps,_,_,_=structure(n,g)
    pred=[0]*n
    layers=[]
    to=[-1]*(n+2*len(g))
    for i,(a,b) in enumerate(deps):
        d=max(pred[a],pred[b])
        pred.extend((d+1,d+1))
        while len(layers)<=d:layers.append([])
        layers[d].append(i)
        to[a]=to[b]=i
    colors=[0]*len(g)
    for layer in reversed(layers):
        sig={i:tuple(-1 if j<0 else (pred[n+2*j],colors[j])
                     for j in to[n+2*i:n+2*i+2]) for i in layer}
        # The order within this layer is deterministic across isomorphisms.
        rank={s:r for r,s in enumerate(sorted(set(sig.values()),key=repr))}
        for i in layer:colors[i]=rank[sig[i]]
    families={}
    for i in layers[0]:families.setdefault(colors[i],[]).append(i)
    best=None
    for choice in product(*(permutations(families[t]) for t in sorted(families))):
        port=[0]*(n+2*len(g))
        count=0
        for group in choice:
            for i in group:
                port[n+2*i],port[n+2*i+1]=2*count+1,2*count+2
                count+=1
        key=[len(layers[0])]
        for layer in layers[1:]:
            key.append(len(layer))
            row=[]
            for i in layer:
                p,q=deps[i]
                x,y=port[p],port[q]
                row.append((min(x,y),max(x,y),i))
            for x,y,i in sorted(row):
                key.extend((x,y))
                port[n+2*i],port[n+2*i+1]=2*count+1,2*count+2
                count+=1
        code=bytes(key)
        if best is None or code<best:best=code
    return best

def scan(source,maxbases=0,output=None):
    hist=Counter()
    examples={}
    had=set()
    for i,line in enumerate(source):
        if maxbases and i>=maxbases:break
        g=parse(line)
        if len(g)!=30:raise ValueError('expected 30 gates')
        sig=canonical(13,g)
        if sig in had:continue
        had.add(sig)
        s=Slots(g)
        triples=0
        for marks in s.candidates():
            new=s.lift(marks)
            if verify(14,6,new)!=s.out:raise ValueError(marks)
            code=canonical(14,new)
            examples.setdefault(code,new)
            triples+=1
        hist[triples]+=1
    if output:
        with Path(output).open('x',encoding='ascii') as f:
            for key in sorted(examples):print(encode(examples[key]),file=f)
    print('base classes',len(had),'slot triple histogram',sorted(hist.items()))
    print('distinct valid lifts up to port DAG isomorphism',len(examples))

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    with a.input.open(encoding='ascii') as source:
        scan(source,a.limit,a.out)
