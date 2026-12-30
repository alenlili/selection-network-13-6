"""Stable identifiers for the complete first two layers."""
from pathlib import Path
from shapes import all_shapes,parse,signature,layers,check,lengths
from functools import lru_cache
from collections import Counter
import sys
wd=Path(__file__).resolve().parent.parent

def group(m,s):
    return sum((a^b)&1 for a,b in parse(s) if b<2*m)

def candidates():
    for m in range(3,7):
        for s,f in sorted(all_shapes(m)):
            yield f'{m}-{s}',m,s,group(m,s),f

@lru_cache(None)
def lookup(m):
    return {signature(m,parse(s)):key for key,w,s,x,f in candidates() if w==m}

def identify(net):
    m,g=layers(net)
    return lookup(m)[g]

def gates(raw):
    assert len(raw)==60
    return parse(raw)

def verify(key,raw):
    m,s=key.split('-')
    p=gates(raw)
    check(p)
    assert identify(p)==key
    return lengths(p)

def main():
    d=Counter()
    lines=['id\tm\tsecond\tcross\tcomponents']
    for key,m,s,x,f in candidates():
        d[m,min(x,2)]+=1
        lines.append(f'{key}\t{m}\t{s}\t{x}\t{f}')
    out=wd/'handoff/shapes.tsv'
    content='\n'.join(lines)+'\n'
    if '--emit' in sys.argv:out.write_bytes(content.encode('ascii'))
    else:assert out.read_text(encoding='ascii')==content
    for i in range(3):
        row=[d[m,i]for m in range(3,7)]
        print(('zero','one','more')[i],*row,sum(row))

if __name__=='__main__':main()
