"""Replay the actual rows printed in the marked witness tables by bit columns."""
from pathlib import Path
from math import comb
from ast import literal_eval
import re
if not __debug__:raise RuntimeError('enable assertions')
log=Path(__file__).parent.parent/'data/marked.txt'
lines=log.read_text().splitlines()
assert len(lines)==16
allbits=(1<<16384)-1
inputs=[allbits//(1+2**(1<<i))<<(1<<i) for i in range(14)]
layer={i:sum(1<<x for x in range(16384) if x.bit_count()==i) for i in (6,7,8)}
def execute(start,seq):
    out=start[:]
    for a,b in seq:
        assert 0<=a<14 and 0<=b<14 and a!=b
        out[a],out[b]=out[a]&out[b],out[a]|out[b]
    return out
def good(out,goal):
    result=allbits
    for j,col in enumerate(out):result&=col if goal>>j&1 else ~col
    return result

for i in range(0,16,4):
    k,num,target,z=map(int,re.fullmatch(r'k (\d+) ordinary (\d+) target (\d+) deleted (\d+) contacts .*',lines[i]).groups())
    tag,s,c,w,cnt,bad=re.fullmatch(r'(pair|triple) (\(.*\)) cut (\d+) wire (\d+) all pass (\d+) failures outside (\d+)',lines[i+1]).groups()
    ids=literal_eval(s)
    c,w,cnt,bad=map(int,(c,w,cnt,bad))
    assert len(set(ids))==len(ids)==(3 if tag=='triple' else 2)
    prefix,suffix=([tuple(map(int,g.split(':'))) for g in l.split()] for l in lines[i+2:i+4])
    assert len(prefix)==c and len(suffix)==34-c and num==comb(14,k)
    assert (layer[k]&~good(execute(inputs,prefix+suffix),target))==0
    if tag=='triple':
        a,b,t=ids
        assert prefix[0]==(a,b)
        alternative=[(a,t)]+prefix[1:]
        assert (layer[k]&~good(execute(inputs,alternative+suffix),target))==0
    x=execute(inputs,prefix)
    label=layer[k-1]
    for j in ids:label&=inputs[j]
    if tag=='triple':assert not any((u^v)&label for u,v in zip(x,execute(inputs,alternative)))
    ok=layer[k-1]&~x[w]
    x[w]=allbits
    ok&=good(execute(x,suffix),target)
    assert (label&~ok)==0 and label.bit_count()==cnt and (layer[k-1]^ok).bit_count()==bad
    print(k,tag,ids,c,w,cnt,bad,'verified')
