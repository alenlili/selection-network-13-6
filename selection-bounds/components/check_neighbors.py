"""Cross-check the five added tables and the three-member shallow neighborhood."""
from pathlib import Path
import sys
from verify import root,prior,canonical,parse,cube,test,levels,text

from audit_components import audit,drops,choices

from slots import insert
x,six=cube()
nets=[parse(t) for t in (root/'neighbors.txt').read_text().splitlines()]
assert len(nets)==5
total=0
for i,g in enumerate(nets,1):
    out=test(g,x,six)
    n,b,v,opt,target,top=insert(g)
    assert list(out)==target and b>0
    print('additional',i,'depth',levels(g),'triples',n,'min loss',b)
    total+=n
print('total additional triples',total)
seed=parse((root/'short.txt').read_text())
old=parse((root/'example.txt').read_text())
small=[seed]+nets[-2:]
ids={canonical(14,g)[0] for g in small}
assert len(ids)==3 and canonical(14,old)[0] not in ids
assert all(levels(g)<14 for g in small)
base=set()
for g in small:
    for z in drops(g):
        k=canonical(13,z)[0]
        if k in base:continue
        base.add(k)
        if any(canonical(14,h)[0] not in ids for h in choices(z)):
            print('one-hop set has outgoing edge, no closure claimed')
            raise SystemExit(2)
print('checking closure of small set')
file=root/'small.txt'
file.write_text(''.join(text(g)+'\n' for g in small),encoding='ascii')
tops,bottoms=audit(file,root/'short.txt')
assert tops==ids and base==bottoms
