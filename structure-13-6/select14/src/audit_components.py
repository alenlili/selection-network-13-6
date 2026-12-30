"""Verify closure and cardinality of two marked-contraction components.

Use sibling classes/circuits.py for a second canonicalization algorithm.
Suffix simulation, not backward propagation, determines repair sets here.
"""
from pathlib import Path
import sys
from collections import Counter,defaultdict
from itertools import product
from math import factorial
from fractions import Fraction
here=Path(__file__).resolve()
sys.path.insert(0,str(here.parents[2]/'classes'))
from circuits import canonical,select,columns,read_gates
def read_line(s):
    return read_gates(s,14,33)
def drops(g):
    for i in range(14):
        vanished=i
        contracted=[]
        length=0
        ids=[j-(j>i) for j in range(14)]
        for a,b in g:
            if vanished not in (a,b):
                contracted.append((ids[a],ids[b]))
            else:
                length+=1
                if vanished==b:
                    ids[a],ids[b]=ids[b],ids[a]
                    vanished=a
        if length==3:
            yield tuple(contracted)
        assert 1<=length<=3

def choices(net):
    selected=select(13,6,net)
    initial,mask=columns(13,5)
    vals=list(initial)
    wire=list(range(13))
    start=[-1]*13
    end=[30]*73
    pred=[set() for _ in range(13)]
    ports=list(range(13))
    for d,(i,j) in enumerate(net):
        p,q=ports[i],ports[j]
        a,b=vals[p],vals[q]
        vals.extend((a&b,a|b))
        wire.extend((i,j))
        start.extend((d,d))
        end[p]=end[q]=d
        anc=pred[p]|pred[q]|{d}
        pred.extend((anc,anc))
        ports[i],ports[j]=13+2*d,14+2*d
    bad=[]
    for e in range(73):
        x=list(initial)
        for j,(a,b) in enumerate(net):
            if j==end[e]:
                x[wire[e]]=mask
            x[a],x[b]=x[a]&x[b],x[a]|x[b]
        if end[e]==30:
            x[wire[e]]=mask
        full=mask
        for a in selected:full&=x[a]
        bad.append(mask^vals[e] if not full else (mask^vals[e])&~full)
    # A slot is represented by a wire and by the time it is consumed.
    # Insertions at arbitrary gates on other strands do not affect its value.
    for a in range(73):
        if bad[a]:continue
        for b in range(73):
            if a==b or end[b] in pred[a] or vals[a]&bad[b]:continue
            remain=vals[a]&vals[b]
            passed=pred[a]|pred[b]
            for c in range(73):
                if c in (a,b) or end[c] in passed or (bad[c]|vals[c])&remain:continue
                g=[]
                used=set()
                for v in (a,b,c):
                    for t in sorted(pred[v]-used):
                        g.append(net[t])
                    used.update(pred[v])
                    g.append((13,wire[v]))
                g.extend(net[t] for t in range(30) if t not in used)
                yield tuple(g)
def audit(src,seed):
    records=[read_line(s) for s in Path(src).read_text().splitlines()]
    ids={}
    markcount=[]
    autos=[]
    for i,g in enumerate(records):
        select(14,6,g)
        key,aut=canonical(14,g)
        assert key not in ids
        ids[key]=i
        markcount.append(0)
        autos.append(aut*(1<<len(key[0])))
    root=ids[canonical(14,read_line(seed.read_text()))[0]]
    bases={}
    incident=defaultdict(set)
    for i,g in enumerate(records):
        for z in drops(g):
            code,aut=canonical(13,z)
            bases.setdefault(code,(z,aut*(1<<len(code[0]))))
            incident[code].add(i)
            markcount[i]+=1
    edges=[set() for g in records]
    counts=Counter()
    degrees=Counter()
    mass=[Fraction(0) for g in records]
    for key,(z,order) in bases.items():
        found=Counter()
        for g in choices(z):
            select(14,6,g)
            idx=ids[canonical(14,g)[0]]
            found[idx]+=1
            mass[idx]+=Fraction(autos[idx],order*markcount[idx])
        assert set(found)==incident[key]
        counts[sum(found.values())]+=1
        degrees[len(found)]+=1
        for v in found:edges[v].update(found)
    assert all(v==1 for v in mass)
    seen={root}
    todo=[root]
    while todo:
        for j in edges[todo.pop()]-seen:
            seen.add(j)
            todo.append(j)
    assert len(seen)==len(records)
    print(src,'verified connected and closed')
    print('members',len(records),'bases',len(bases),'triples per base',sorted(counts.items()))
    print('incident members per base',sorted(degrees.items()))
    print('marked inputs',sorted(Counter(markcount).items()))
    print('automorphisms incl paired inputs',sorted(Counter(autos).items()),'mass',sum(mass))
    return set(ids),set(bases)
if __name__=='__main__':
    root=here.parents[1]/'runs'
    v0,b0=audit('runs/c0.txt',root/'upper33.txt')
    v1,b1=audit('runs/c1.txt',root/'upper33_seed16.txt')
    assert not v0&v1 and not b0&b1
    print('disjoint sets verified')
