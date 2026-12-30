"""Earliest second-layer source graphs. Components are paths or cycles."""
from itertools import product, permutations
from collections import Counter
from functools import lru_cache

def components(m):
    # tuple(size, fresh count, name, pairs). Endpoint -1 means new input.
    for l, r in product(range(2),repeat=2):
        yield 1,l+r,f"i{l}{r}",((0,-1),)*l+((1,-1),)*r
    for n in range(2,m+1):
        for c in product(range(2), repeat=n):
            rev=tuple(1-j for j in c[::-1])
            h=''.join(map(str,c))
            mid=tuple((2*j+c[j],2*(j+1)+1-c[j+1]) for j in range(n-1))
            for l,r in product(range(2),repeat=2):
                if (c,l,r)<=(rev,r,l):
                    yield n,l+r,f"p{h}.{l}{r}",mid+((1-c[0],-1),)*l+((2*n-2+c[-1],-1),)*r
            if all(c<=t[j:]+t[:j] for t in [c,rev] for j in range(n)):
                yield n,0,f"c{h}",mid+((2*n-2+c[-1],1-c[0]),)

def forests(m):
    lst=tuple(components(m))
    def rec(a,f,i,sofar):
        if a==m:
            yield sofar
            return
        for j in range(i,len(lst)):
            n,r,name,pairs=lst[j]
            if a+n>m:break
            if 2*m+f+r>13:continue
            yield from rec(a+n,f+r,j,sofar+(lst[j],))
    yield from rec(0,0,0,())

def image(m,forest):
    off,r=0,2*m
    gates=[]
    for n,f,name,pairs in forest:
        for a,b in pairs:
            if b<0:gates.append((a+off,r));r+=1
            else:gates.append(tuple(sorted((a+off,b+off))))
        off+=n*2
    return tuple(sorted(gates))

def tostr(gates):
    return ''.join(f'{i:x}{j:x}' for i,j in sorted(gates))
def parse(st):
    return tuple((int(i,16),int(j,16)) for i,j in zip(st[::2],st[1::2]))

def all_shapes(m):
    for f in forests(m):
        g=image(m,f)
        if g:yield tostr(g),'+'.join(x[2] for x in f)

def signature(m,s):
    def each():
        for p in permutations(range(m)):
            def port(i):return 2*p[i//2]+i%2 if i<2*m else 2*m
            yield tuple(sorted(tuple(sorted((port(i),port(j)))) for i,j in s))
    return min(each())

def layers(net):
    d=[0]*13
    v=[None]*13
    edges=[]
    m=0
    for a,b in net:
        r=1+max(d[a],d[b])
        if r==1:
            v[a],v[b]=2*m,2*m+1
            m+=1
        elif r==2:edges.append((v[a],v[b]))
        d[a]=d[b]=r
    return m,signature(m,tuple(tuple(2*m if j is None else j for j in e) for e in edges))

def lengths(net):
    v=[[0]*13 for _ in range(2)]
    for a,b in net[::-1]:
        for e,p in enumerate((a,b)):
            v[e][a]=v[e][b]=v[e][p]+1
    return tuple(map(max,v))

def check(net):
    assert len(net)==30
    x=[i for i in range(8192) if i.bit_count()==6]
    for a,b in net:
        assert 0<=a<13 and 0<=b<13 and a!=b
        m=1<<a|1<<b
        assert any(v&m==1<<a for v in x) and any(v&m==1<<b for v in x)
        x=[v^m if v&m==1<<a else v for v in x]
    assert len(set(x))==1
    return x[0]

if __name__=='__main__':
    for m in range(1,7):
        shapes=dict(all_shapes(m))
        print(m,len(shapes),sum('c00' not in a.split('+') for a in shapes.values()),
              sorted(Counter(len(s)//2 for s in shapes).items()))
