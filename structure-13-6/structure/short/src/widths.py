"""Prove the exact (number of sources, second-layer width, crossings) table."""
from checkall import certify,wd
from interface import candidates
import csv,sys

def summary(name,emit=False):
    with (wd/'handoff'/name).open(encoding='utf-8-sig') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    items=list(candidates())
    assert [a['id'] for a in rows]==[k for k,m,s,x,f in items]
    possible=set()
    verified={}
    for row,(key,m,s,c,_) in zip(rows,items):
        triple=(m,len(s)//2,c)
        if row['status']=='NO':
            assert row['proof']!='-'
            continue
        possible.add(triple)
        if row['status']=='YES' and triple not in verified:
            assert certify(key,row['witness'])==row['sample_length']
            verified[triple]=(key,row['witness'])
    assert possible==set(verified) and len(possible)==48
    print('triples',len(possible))
    for c in range(4):
        for m in range(3,7):
            values=sorted(t for a,t,b in possible if (a,b)==(m,c))
            if values:print(c,m,*values)
    target=wd/'handoff/widths.tsv'
    if emit:
        lines=['m\tsecond_width\tcross\tid\twitness']
        for (m,t,c),(k,w)in sorted(verified.items()):
            lines.append(f'{m}\t{t}\t{c}\t{k}\t{w}')
        target.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    with target.open(encoding='ascii') as f:
        seen=set()
        for r in csv.DictReader(f,delimiter='\t'):
            cert=certify(r['id'],r['witness'])
            a,s=r['id'].split('-')
            x=next(c for j,m,v,c,g in items if j==r['id'])
            key=(int(a),len(s)//2,x)
            assert key==(int(r['m']),int(r['second_width']),int(r['cross'])) and key not in seen
            seen.add(key)
    assert seen==possible
if __name__=='__main__':summary(sys.argv[1],'--emit' in sys.argv)
