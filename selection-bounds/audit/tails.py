"""Finite checks for SIX and the complete low tree in OUTLET."""
from itertools import combinations
from functools import cache
if not __debug__:raise RuntimeError("enable assertions")

def test(n,p):
    # Represent every column literally on all weight-six inputs.
    full=sum(1<<x for x in range(1<<n) if x.bit_count()==6)
    universe=(1<<(1<<n))-1
    columns=[full & ((universe//(1+(1<<2**i)))<<2**i) for i in range(n)]
    inp=iter(columns);sides=[]
    def S():
        a,b=next(inp),next(inp)
        sides.append((a&b,1,-1))
        return a|b
    def meet(a,b):
        sides.append((a|b,-1,2))
        return a&b
    def J():return meet(S(),S())
    def row(t):return meet({5:lambda:next(inp),6:S,8:J}[t](),J())
    a,b=row(p),row(8)
    assert not a&b
    start=sides+[(a|b,-1,-1)]+[(x,0,0) for x in inp]
    assert len(start)==n-1 and all(0<x<full for x,_,_ in start)
    arcs=zeros=0
    # Ignore every residual obligation other than an immediate zero on L,
    # immediate one on H, and the two route limits for the fresh inputs.
    # In particular, discovering ANY first one would fail this check.
    @cache
    def explore(state):
        nonlocal arcs,zeros
        assert state
        for i,j in combinations(range(len(state)),2):
            a,l1,h1=state[i]; b,l2,h2=state[j]
            lo,hi=a&b,a|b
            if lo==a or lo==b:continue
            l,h=max(l1,l2),max(h1,h2)
            if l==1 and lo:continue
            if h==2 and hi!=full:continue
            assert hi!=full
            new=[v for r,v in enumerate(state) if r not in (i,j)]
            if lo:new.append((lo,1 if l==0 else -1,-1))
            else:zeros+=1
            new.append((hi,-1,h+1 if h>=0 else -1))
            arcs+=1
            explore(tuple(sorted(new)))
    explore(tuple(sorted(start)))
    print('n',n,'trees',p,8,'states',explore.cache_info().currsize,'arcs',arcs,'further zeros',zeros)

def tree():
    cases=0;hot=[set() for _ in range(8)]
    for x in range(65536):
        if x.bit_count()!=8:continue
        cases+=1
        layer=[x>>i&1 for i in range(16)]
        ports=[]
        while len(layer)>1:
            ports += [a|b for a,b in zip(layer[::2],layer[1::2])]
            layer=[a&b for a,b in zip(layer[::2],layer[1::2])]
        h,r=ports[:8],ports[8:]
        assert not layer[0] and (not any(r) or any(r[:4]))
        assert r[-1]==(x in (255,65280))
        if sum(h)==7:
            assert sum(r)==1
            hot[h.index(0)].add(r.index(1))
    assert all(z==set(range(4)) for z in hot)
    print('tree rows',cases,'attained H/K combinations',sum(map(len,hot)))
for n in (15,16):
    for p in (5,6,8):
        if p+8<=n:test(n,p)
tree()
