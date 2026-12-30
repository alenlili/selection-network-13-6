"""Exhaustive 4-wire image table, conditional on L1 and the two exclusions."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
GATES = tuple(combinations(range(4), 2))
CUBE = frozenset(range(16))
CENTRE = (0,1),(0,2),(0,3),(1,2)
HALVER = (0,1),(2,3),(0,3),(1,2)
DIAMOND = (0,1),(2,3),(0,2),(1,3)
UPPER = (0,1),(0,2),(1,2),(2,3)
PERMS = list(permutations(range(4)))
RENAME = [[sum(((x >> i) & 1) << p[i] for i in range(4)) for x in CUBE]
          for p in PERMS]

def require(condition, why):
    if not condition:
        raise ValueError(why)

@cache
def canonical(rows):
    return min(tuple(sorted(p[x] for x in rows)) for p in RENAME)

@cache
def gate(rows, i, j):
    a,b = 1<<i,1<<j
    return frozenset(x ^ (a|b) if (x & (a|b)) == a else x for x in rows)

def simulate(word):
    z = CUBE
    for i,j in word:
        z = gate(z,i,j)
    return z

def encode(word):
    return ''.join(f'{i}{j}' for i,j in word) or '-'

def generators():
    start = canonical(CUBE)
    words = {start: ()}
    edges = {}
    pending = [start]
    for key in pending:
        X = simulate(words[key])
        edges[key] = set()
        for pair in GATES:
            Y = canonical(gate(X,*pair))
            edges[key].add(Y)
            if Y not in words:
                words[Y] = words[key]+(pair,)
                pending.append(Y)
    return words,edges

def read_net(tokens):
    net = tuple(tuple(map(int,t.split(':'))) for t in tokens)
    require(len(net)==30 and all(0<=a<13 and 0<=b<13 and a!=b
                                 for a,b in net), 'invalid net')
    return net

@cache
def binary(n):
    return tuple(sum(1<<x for x in range(1<<n) if (x>>i)&1) for i in range(n))

def full_verify(net):
    col = list(binary(13))
    for a,b in net:
        col[a],col[b]=col[a]&col[b],col[a]|col[b]
    single=0
    for x in range(1<<13):
        if x.bit_count()==6:single|=1<<x
    high = [i for i,x in enumerate(col) if x & single == single]
    require(len(high)==6 and all(not(col[j]&~col[i])
            for i in high for j in range(13) if j not in high),'binary failure')
    return high

def samples():
    upper={}
    for line in (HERE/'upper4.txt').read_text(encoding='ascii').splitlines():
        d,*tokens = line.split()
        d=int(d)
        p=read_net(tokens)
        full_verify(p)
        wires=sorted({t for pair in p[:d] for t in pair})
        require(len(wires)==4,'4-wire support')
        local=tuple((wires.index(a),wires.index(b)) for a,b in p[:d])
        key=canonical(simulate(local))
        upper[key]=30-d
    require(len(upper)==3,'three seeds')
    return upper

def residuals():
    words,edges=generators()
    require(len(words)==18,'image count')
    lower={X:30-len(P) for X,P in words.items()}
    for P in [CENTRE,HALVER]:
        lower[canonical(simulate(P))]=27
    high={X:40 for X in words}
    high.update(samples())
    for _ in range(len(words)):
        for X,row in edges.items():
            for Y in row:
                lower[Y]=max(lower[Y],lower[X]-1)
                high[X]=min(high[X],high[Y]+1)
    require(lower==high,'residual gap')
    require(len({z for z in simulate(HALVER) if z.bit_count()==2})==1
         and len({z for z in simulate(DIAMOND) if z.bit_count()==2})==2,
            'diamond and halver')
    return words,high

def circuit(P):
    # All orderings inside each earliest layer, at most two gates per layer.
    last=[0]*4
    port=[None]*4
    layers=defaultdict(list)
    for j,(a,b) in enumerate(P):
        lev=1+max(last[a],last[b])
        last[a]=last[b]=lev
        layers[lev].append((j,port[a],port[b]))
        port[a],port[b]=(j,0),(j,1)
    def label(order):
        table={None:0}
        code=[]
        seq=0
        for layer in order:
            part=[]
            for j,a,b in layer:
                part.append(tuple(sorted((table[a],table[b]))))
                table[j,0],table[j,1]=seq+1,seq+2
                seq+=2
            code.append(tuple(part))
        return tuple(code)
    return min(label(order) for order in product(*(
        permutations(layers[t]) for t in range(1,max(last)+1))))

def census():
    words,cost=residuals()
    accepted=Counter()
    diagrams=defaultdict(set)
    images=defaultdict(set)
    for d in range(6):
        for Q in product(GATES,repeat=d):
            X=canonical(simulate(Q))
            if d+cost[X]==30:
                accepted[d]+=1
                diagrams[d].add(circuit(Q))
                images[d].add(X)
    require([accepted[d] for d in range(6)]==[1,6,30,120,144,12],'words')
    require([len(diagrams[d]) for d in range(6)]==[1,1,3,10,10,1],'DAG')
    for X,Q in words.items():
        yield f"image {len(Q)} {encode(Q)} {cost[X]} "+''.join(f'{x:x}' for x in X)
    for d in range(6):
        yield f'accepted {d} {accepted[d]} {len(diagrams[d])} {len(images[d])}'

if __name__=='__main__':
    print(*census(),sep='\n')
