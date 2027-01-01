"""Independent literal binary replay and reverse gate distances."""
from pathlib import Path
from collections import Counter
from ast import parse, walk, Assign
import re
if not __debug__: raise RuntimeError("enable assertions")
l6=Path(__file__).resolve().parents[1]
upper=l6/'upper'
snap=l6/'data/baseline'
total=0

def table(s):
    return [tuple(map(int,z.split(':'))) for z in s.split()]

def get(name):
    return (upper/name).read_text().strip()

def run(n,k,gates,target=None,layers=None,minimum=None):
    global total
    levels=[0]*n
    for i,(a,b) in enumerate(gates):
        assert 0<=a<n and 0<=b<n and a!=b
        levels[a]=levels[b]=1+max(levels[a],levels[b])
        if layers is not None: assert levels[a]==layers[i]
    # The selected k positions are recovered with one exact-weight row.
    def simulate(x):
        for a,b in gates:
            if x[a]>x[b]:x[a],x[b]=x[b],x[a]
        return x
    selected=simulate([1]*k+[0]*(n-k))
    if target is not None: assert selected==target
    for r in range(1<<n):
        x=simulate([(r>>j)&1 for j in range(n)])
        if minimum is not None: assert x[minimum]==int(r==(1<<n)-1)
        assert sum(y for y,z in zip(x,selected) if z)==min(k,r.bit_count())
    total+=1<<n
    distances=[]
    for sign in [0,1]:
        d=[0]*n
        for g in reversed(gates):
            d[g[0]]=d[g[1]]=1+d[g[sign]]
        distances.append(tuple(sorted(Counter(d).items())))
    return max(levels),tuple(distances)

route=[]
for n,k,c,old,d in [(15,6,37,11,9),(15,7,37,14,12),(16,6,40,12,9),(16,7,41,13,11),(16,8,42,14,11)]:
    text=get(f'u{n}_{k}.txt')
    network=table(text)
    layers=[i for i,l in enumerate(text.splitlines(),1) for _ in table(l)]
    assert len(network)==c
    result,stat=run(n,k,network,[1]*k+[0]*(n-k),layers)
    assert result==d
    if (n,k)==(15,7):route.append(stat)
    depths=[]
    for f in sorted(snap.glob(f'top*_of_{n}_L{c}D*.txt')):
        h,L=map(int,re.fullmatch(r'top(\d+)_of_\d+_L\d+D(\d+)',f.stem).groups())
        if h not in (k,n-k):continue
        source=table(f.read_text())
        assert len(source)==c
        if h!=k:source=[(b,a) for a,b in source]
        z,_=run(n,k,source)
        depths.append(z)
        assert L==z
    print(n,k,c,sorted(depths),'->',result)
    assert min(depths)==old
for line in get('other157.txt').splitlines():
    network=table(line);assert len(network)==37
    depth,stat=run(15,7,network,[1]*7+[0]*8)
    route.append(stat)
assert len(route)==len(set(route))==6
actual=[tuple(tuple(dict(side).get(i,0) for i in (2,3,4)) for side in z) for z in route]
assert actual==[((1,14,0),(1,14,0)),((2,13,0),(2,13,0)),((2,13,0),(1,13,1)),
                ((1,14,0),(0,15,0)),((3,12,0),(0,15,0)),((1,14,0),(1,12,2))]
print('15/7',actual)
assert [(j,a,b) for j,(a,b) in enumerate(network,1) if not a*b]==[(1,12,0),(9,6,0),(13,8,0),(19,2,0)]
base=[(a-1,b-1) for a,b in network if a*b]
assert base==table((l6/'data/base146.txt').read_text())
print('14/6 after removal',run(14,6,base,[1]*6+[0]*8))
# Read constants only, not code, from the supplementary examples.
data={a.targets[0].id:a.value.value for a in walk(parse((l6/'examples.py').read_text()))
      if isinstance(a,Assign) and getattr(a.targets[0],'id',None) in ('n14','n16')}
def hexes(s):return [(int(x,16),int(y,16)) for x,y in zip(s[::2],s[1::2])]
orig=hexes(data['n14'])
assert len(orig)==33
print('14/7',run(14,7,orig))
fresh=set(range(14));lows=set();highs=set();pairs=0
for a,b in orig:
    if {a,b}<=fresh:
        pairs+=1;lows.add(a);highs.add(b)
    else:
        assert not ({a,b}<=fresh|lows|highs and {a,b}&fresh)
        assert not ({a,b}&lows and {a,b}&highs)
        lows.difference_update((a,b));highs.difference_update((a,b))
    fresh.difference_update((a,b))
assert pairs==6
for suffix,want in [('',{8:7,9:8,12:1}),('89',{8:15,12:1}),('898c',{8:16})]:
    gates=hexes(data['n16']+suffix)
    low=list(range(16))
    for a,b in reversed(gates):low[b]=low[a]
    assert Counter(low)==want
    print('16/8',len(gates),run(16,8,gates,minimum=8 if len(want)==1 else None),want)
print('total binary rows',total)
