"""Check the provenance and negative coverage records for all 2,199 earliest heads."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import csv
D=Path(__file__).resolve().parents[1]
def rows(file):
    with (D/file).open(encoding='utf-8-sig') as f:return {x['id']:x for x in csv.DictReader(f,delimiter='\t')}
def lines(file):
    s=(D/file).read_bytes()
    return s.decode('utf16' if s[:2]==b'\xff\xfe' else 'utf-8-sig').splitlines()
@lru_cache(None)
def empty(path):
    seen=set()
    job=None;unlimited=False
    for line in lines(path):
        a=line.split()
        if not a:continue
        if a[0]=='run':unlimited=a[1:3]==['4','4']
        if a[0]=='task':job=a[1]+'-'+a[2]
        elif a[0] in ('EMPTY','FOUND','LIMIT'):
            if a[0]=='EMPTY' and unlimited and a[1]=='cap=4,4':
                assert job is not None
                seen.add(job)
            job=None
    return seen
def main():
    table=rows('structure/short/handoff/layers.tsv')
    zero=rows('evidence/zero/results.tsv');five=rows('evidence/five/results.tsv')
    reduced=rows('evidence/one/reduce.tsv')
    closed=set()
    for stem in ('m36','all45'):
        a=lines('audit-nocross/'+stem+'.log')
        done={w.split()[1] for w in a if w.startswith('CLOSED ')}
        assert a[-1].split()[:2]==['DONE',str(len(done))] and not (closed&done)
        closed.update(done)
    assert closed=={k for k,v in zero.items() if v['status']=='NO'} and len(closed)==98
    checked={a.split()[1]+'-'+a.split()[2] for a in lines('audit-13/single4/replay.log') if a.startswith('EMPTY ')}
    assert len(checked)==57 and all(table[k]['status']=='NO' and table[k]['cross']=='1' for k in checked)
    assert len(table)==2199 and len(zero)==555 and len(five)==89
    for t in (zero,five,reduced):
        assert all(table[k]['status']==v['status'] for k,v in t.items())
    counts=Counter()
    for key,row in table.items():
        status,x,ref=row['status'],int(row['cross']),row['proof']
        if status=='YES':counts['witness']+=1;continue
        assert status=='NO'
        if x==0:assert key in closed;counts['zero']+=1
        elif x>=2:assert ref=='DOUBLE.md';counts['census']+=1
        elif ref.startswith('reduce-'):
            assert reduced[key]['proof']==ref
            counts['reduction']+=1
        else:
            f=Path(ref.split('#')[0]).name
            if ref.startswith('cross5/'):
                assert ref=='cross5/'+five[key]['proof']
                which='five/'
            else:which='one/'
            assert key in empty('evidence/'+which+f),(f,key)
            counts['searched']+=1
    assert counts==dict(witness=875,zero=98,census=907,reduction=61,searched=258)
    print('PASS sources',dict(counts),'4-source one-cross independent EMPTY records',len(checked))
if __name__=='__main__':main()
