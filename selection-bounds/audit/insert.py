"""Independent three-slot insertion via forward replay of a forced 1 at every slot."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import sys
if not __debug__:raise RuntimeError('enable assertions')
root=Path(__file__).resolve().parents[1]
bases=root/'data'
def decode(line):
    return [tuple(map(int,g.split(':'))) for g in line.split()]
def play(x,seq):
    x=list(x)
    for a,b in seq:
        assert 0<=a<len(x) and 0<=b<len(x) and a!=b
        x[a],x[b]=x[a]&x[b],x[a]|x[b]
    return x
def inputs(k):
    x=[0]*14
    for r,u in enumerate(combinations(range(14),k)):
        for i in u:x[i]|=1<<r
    return x,(1<<(r+1))-1
five,full5=inputs(5)
six,full6=inputs(6)

def inspect(seq):
    assert len(seq)==33
    final=play(six,seq)
    assert final.count(full6)==6 and final.count(0)==8
    dest=[i for i,v in enumerate(final) if v]
    # Calculate descendants by running a data-flow dependency test for each
    # slot separately. The later chosen slot must not feed an earlier one.
    slots=[(0,i) for i in range(14)]+[(j,i) for j,g in enumerate(seq,1) for i in g]
    prohibited=[{i} for i in range(80)]
    value=[];win=[]
    for idx,(d,i) in enumerate(slots):
        values=play(five,seq[:d])
        value.append(values[i])
        values[i]=full5
        y=play(values,seq[d:])
        ok=full5^value[-1]
        for k in dest:ok&=y[k]
        win.append(ok)
        reach={i}
        for s,(a,b) in enumerate(seq[d:],d):
            if a in reach or b in reach:
                reach.update((a,b))
                prohibited[14+2*s].add(idx)
                prohibited[15+2*s].add(idx)
    options=[set(range(80))-s for s in prohibited]
    least=full5.bit_count()
    count=0
    for i in range(80):
        for j in options[i]:
            # Score every legal triple, including those with earlier failures.
            scored=win[i]|(value[i]&win[j])
            waiting=value[i]&value[j]
            for k in options[i]&options[j]:
                count+=1
                loss=2002-(scored|(waiting&win[k])).bit_count()
                if loss<least:least=loss
    return count,least

def near():
    g=decode((root/'data/near1.txt').read_text())
    assert len(g)==36 and all(14 not in p for p in g[5:])
    failures=[]
    for r in range(32768):
        x=[r>>i&1 for i in range(15)]
        y=play(x,g[:5])
        assert y[14]==int((r&0x4662)==0x4662)
        z=play(y,g[5:])
        if max(z[6:])>min(z[:6]):
            failures.append((r,sum(v<<i for i,v in enumerate(z))))
    assert failures==[(0x4662,0x403e)]
    print('near',[(hex(r),hex(t)) for r,t in failures],flush=True)
near()
if sys.argv[1:]==['--near-only']:raise SystemExit(0)
for i,expected in enumerate([(678176,{5:3}),(39356256,{1:180})]):
    count=0; histogram=Counter()
    for raw in (bases/f'c{i}.txt').read_text().splitlines():
        c,v=inspect(decode(raw));count+=c;histogram[v]+=1
    print(i,count,histogram,flush=True)
    assert (count,histogram)==expected
