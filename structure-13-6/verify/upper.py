"""Exhaustive 4-wire check and independent 13-wire witness replay. Python >=3.10."""
from itertools import permutations, product
from pathlib import Path
from collections import Counter
import sys

def require(b):
    if not b:
        raise ValueError('verification failed')

def apply(gates, x):
    v = list(x)
    for i,j in gates:
        v[i],v[j] = sorted((v[i],v[j]))
    return tuple(v)

def layer(n):
    return product((0,1),repeat=n)

def image(gates, n=4):
    return frozenset(apply(gates,x) for x in layer(n))

def masks(rows):
    return sorted(sum(v<<i for i,v in enumerate(r)) for r in rows)

def halver(rows):
    # Test every choice of outputs on every row, without the weight reduction.
    return [p for p in range(16) if p.bit_count()==2 and
            all(sum(v for i,v in enumerate(r) if (p>>i)&1)==min(2,sum(r)) for r in rows)]

def four():
    ref = image(((0,1),(0,2),(1,2),(1,3)))
    orbit = {frozenset(tuple(r[i] for i in p) for r in ref)
             for p in permutations(range(4))}
    require(halver(ref)==[12])
    print('reference min-to-first 01 02 12 13:', masks(ref), 'orbit',len(orbit))
    total,valid = Counter(),Counter()
    for gate in product(permutations(range(4),2),repeat=4):
        one = all(i<j for i,j in gate)
        total['directed']+=1
        total['ascending']+=one
        out=image(gate)
        ok=halver(out)
        require(bool(ok)==(len([r for r in out if sum(r)==2])==1))
        if ok:
            require(len(ok)==1 and out in orbit)
            valid['directed']+=1
            valid['ascending']+=one
    print('halvers',dict(valid),'of',dict(total))
    require(valid==dict(directed=1344,ascending=84))

def witness(gates, m):
    require(len(gates)==m and all(0<=i<13 and 0<=j<13 and i!=j for i,j in gates))
    for x in layer(13):
        y=apply(gates,x)
        require(sorted(y[:7])+sorted(y[7:])==sorted(x))
    if m==30:
        require(all(apply(gates[:3],x)==tuple(sorted(x)) for x in layer(3)))
    else:
        require(halver(image(gates[:4])))
    print(m,'gates verified on all 8192 inputs, top group 7..12')

def replay(path):
    raw=Path(path).read_text(encoding='utf-8-sig').splitlines()
    require(len(raw)==4)
    networks=[]
    for idx,m in [(0,30),(2,31)]:
        n,*pairs=raw[idx].split()
        require(n==str(m))
        gates=tuple(tuple(map(int,p.split(':'))) for p in pairs)
        witness(gates,m)
        networks.append(gates)
    a,b=networks
    x,y=image(a[:4]),image(b[:5])
    require(a[4:]==b[5:] and y<x)
    print('31-prefix(5)',masks(y),'strictly included in 30-prefix(4)',masks(x))
    for g,m in zip(networks,(30,31)):
        try:
            witness(g[:-1]+(g[-1][::-1],),m)
        except ValueError:
            continue
        raise ValueError('negative control passed')
    print('reversed final gate rejected on both witnesses')

if __name__=='__main__':
    four()
    replay(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'evidence/witnesses.txt')
