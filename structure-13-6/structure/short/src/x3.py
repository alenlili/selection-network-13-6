"""Exact anchored three-cross representatives. Only standard library outside shapes.py."""
from pathlib import Path
from collections import Counter
from itertools import permutations
from functools import lru_cache
from shapes import parse, tostr, lengths
import sys

wd=Path(__file__).resolve().parent.parent
first=parse("0123456789")
cross=parse("032569")
prefix=first+cross
n=13
allm=(1<<1716)-1

def columns():
    values=[i for i in range(1<<n) if i.bit_count()==6]
    assert len(values)==1716
    return tuple(sum(((x>>j)&1)<<i for i,x in enumerate(values)) for j in range(n))
initial=columns()

def simulate(net):
    v=list(initial)
    for a,b in net:
        x,y=v[a],v[b]
        assert x&~y and y&~x
        v[a]=x&y;v[b]=x|y
    assert all(i in [0,allm] for i in v)
    return sum(1<<j for j in range(n) if v[j])

def read(f):
    graph={0:{}}
    rows=f.read_text(encoding="ascii").splitlines()
    n,k,r,root=map(int,rows[0].split())
    assert (n,k,r)==(13,6,22)
    for row in rows[1:]:
        u,v,a,b,*p=map(int,row.split())
        assert 0<=v<u<=root and sorted(p)==list(range(n)) and 0<=a<b<n
        d=graph.setdefault(u,{})
        assert (a,b) not in d
        d[a,b]=(v,p)
    @lru_cache(None)
    def count(u):
        return (sum(count(v) for v,p in graph[u].values()) if u else 1)
    print('graph', len(graph),len(rows)-1,'paths',count(root))
    assert count.cache_info().currsize==root+1
    return graph,root

def generate(graph,root):
    # ix: graph coordinate -> actual wire in a gate list oriented to smaller label.
    def walk(u,ix,no,net):
        if u==0:
            assert len(net)==30
            yield net
            return
        choices=[]
        for (a,b),(v,p) in graph[u].items():
            i,j=sorted((ix[a],ix[b]))
            choices.append(((i,j),a,b,p,v))
        for gate,a,b,p,v in sorted(choices):
            if gate in no:continue
            i,j=gate
            nxt=[None]*13
            for g in range(13):nxt[p[g]]=ix[g]
            nxt[p[a]]=i;nxt[p[b]]=j
            yield from walk(v,nxt,{e for e in no if i not in e and j not in e},net+(gate,))
            no.add(gate)
    yield from walk(root,list(range(13)),set(),prefix)

def layers(net):
    # Source IDs in this marked class are fixed by the two directed paths.
    # Endpoints 0..11 index source ports, 12 denotes the single raw input.
    d=[0]*13
    layer={}
    for a,b in net:
        r=1+max(d[a],d[b])
        layer.setdefault(r,[]).append((a,b))
        d[a]=d[b]=r
    return tuple(tuple(sorted(ly))for i,ly in sorted(layer.items()))

def fix(net):
    # Relabel input vertices of the first five sources by their fixed path positions.
    # They are already 0..9 by construction. The only movable inputs are a,b,c.
    # First detect the sixth source, then reorient and name its low,high ports 10,11.
    raw=set(range(10,13))
    source=[g for g in layers(net)[0] if g[0] in raw]
    if not source: return None
    (a,b),=source
    r,=raw-{a,b}
    ix=list(range(13))
    ix[a],ix[b],ix[r]=10,11,12
    out=[]
    for i,j in net:
        x,y=sorted((ix[i],ix[j]))
        out.append((x,y))
        ix[i],ix[j]=x,y
    assert len(layers(out)[0])==6
    v=layers(out)
    assert v[0]==first+((10,11),) and set(v[1])>=set(cross)
    return v

def main():
    g,root=read(wd/'handoff/x3.graph')
    outs=Counter(); depth=Counter(); paths=Counter(); joint=Counter()
    counts=Counter(); other=0
    for net in generate(g,root):
        assert simulate(net).bit_count()==6
        a=fix(net)
        if a is None:other+=1;continue
        counts[a]+=1
    print("named",sum(counts.values()),"without sixth source",other,"multiplicities",sorted(Counter(counts.values()).items()))
    assert other==0 and set(counts.values())=={3}
    records=[]
    for a in sorted(counts):
        net=sum(a,())
        second=tostr(a[1])
        output=simulate(net)
        h=lengths(net)
        outs[second]+=1;depth[len(a)]+=1;paths[h]+=1;joint[(second,h,len(a))]+=1
        records.append(" ".join([second,''.join(map(str,h)),str(len(a)),f'{output:04x}',tostr_ordered(net)]))
    print("classes",len(counts))
    print("second",sorted(outs.items()))
    print("lengths",sorted(paths.items()))
    print("depth",sorted(depth.items()))
    for k,v in sorted(joint.items()):print("joint",*k,v)
    data="\n".join(records)+"\n"
    f=wd/'handoff/x3.txt'
    if "--emit" in sys.argv:f.write_text(data,encoding="ascii")
    else:assert f.read_text(encoding="ascii")==data

def tostr_ordered(net):
    return ''.join(f'{i:x}{j:x}'for i,j in net)

if __name__=='__main__':main()
