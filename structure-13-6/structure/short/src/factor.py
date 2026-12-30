"""Verify the 3 x 195 normal form directly from the 14-row residual."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from shapes import parse,lengths
from x3 import wd,layers,simulate,tostr_ordered
import sys

codes=("0123456789ab0317254a698aac1a7c7b3b7a275a353667",
       "0123456789ab031c254a698a7a17ac7b3b7a275a353667",
       "0123456789ab031c25691a8a7a475a7b3b57057c373656")
labels=((0,1,4,5,6,7,8,9),)*2+((2,4,1,7,5,6,8,9),)
full=tuple(i for i in range(8192) if i.bit_count()==6)

def step(X,a,b):
    x=1<<a
    z=x|(1<<b)
    return tuple(sorted({v^z if v&z==x else v for v in X}))

def residual(s,ports):
    X=full
    for a,b in parse(s):X=step(X,a,b)
    active={j for j in range(13) if len({x>>j&1 for x in X})==2}
    assert set(ports)==active
    return tuple(sorted(sum((x>>j&1)<<i for i,j in enumerate(ports))for x in X))

def rank(X):
    piv={}
    for x in X:
        y=x^X[0]
        while y:
            h=y&-y
            if h not in piv:piv[h]=y;break
            y^=piv[h]
    return len(piv)

def normalize(seq):
    level=[0]*8
    groups=[[] for _ in range(len(seq)+1)]
    for a,b in seq:
        h=level[a]=level[b]=max(level[a],level[b])+1
        groups[h].append((a,b))
    return tuple(g for layer in groups for g in sorted(layer))

@lru_cache(None)
def tails(X,r):
    if rank(X)>r:return frozenset()
    if r==0:return frozenset([()]) if len(X)==1 else frozenset()
    result=set()
    for a,b in combinations(range(8),2):
        z=(1<<a)|(1<<b)
        flags={x&z for x in X}
        if 1<<a not in flags or 1<<b not in flags:continue
        for seq in tails(step(X,a,b),r-1):
            result.add(normalize(((a,b),)+seq))
    return frozenset(result)

def restore(pre,ports,tail):
    m=list(ports)
    net=list(parse(pre))
    for a,b in tail:
        m[a],m[b]=sorted((m[a],m[b]))
        net.append((m[a],m[b]))
    return sum(layers(net),())

def common(nets):
    def terms(net):
        t=list(range(13));out=set()
        for a,b in net:
            g=frozenset((t[a],t[b]))
            t[a],t[b]=(0,g),(1,g)
            out.add(g)
        return out
    it=iter(nets)
    z=terms(next(it))
    for net in it:z&=terms(net)
    return z

def main():
    x,=set(residual(s,p)for s,p in zip(codes,labels))
    print("rows",len(x),x,"rank",rank(x))
    assert len(x)==14 and rank(x)==7
    T=sorted(tails(x,7))
    print("tails",len(T),tails.cache_info())
    assert len(T)==195
    table=wd/'handoff/tails.txt'
    text=''.join(tostr_ordered(t)+'\n' for t in T)
    if '--emit' in sys.argv:table.write_text(text,encoding='ascii')
    else:assert table.read_text(encoding='ascii')==text
    expected={parse(line.split()[-1]) for line in (wd/'handoff/x3.txt').read_text().splitlines()}
    generated=set()
    for s,p in zip(codes,labels):
        netset=set()
        for tail in T:
            net=restore(s,p,tail)
            assert simulate(net)==0x1f80 and lengths(net)==(3,3)
            netset.add(net)
        print('cut',s,'shared',len(common(netset)),'depth',sorted(Counter(len(layers(net)) for net in netset).items()))
        assert len(common(netset))==23
        generated.update(netset)
    assert generated==expected and len(generated)==585
    print("product verified",len(generated))

if __name__=="__main__":main()
