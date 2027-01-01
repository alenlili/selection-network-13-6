"""Extract four 14-wire cut witnesses from the same 15-wire table."""
from itertools import combinations
from math import comb
from pathlib import Path

def load(dual, triple):
    src = Path(__file__).resolve().parent/'upper'/'u15_7.txt'
    raw = [tuple(map(int, g.split(':'))) for g in src.read_text().split()]
    if triple:
        # The two blocks share their source pair. Either merge can come first.
        raw = [(b,a) for a,b in raw] if dual else raw
        idx = [2,1,7] if dual else [2,1,9]
        for n,i in enumerate(idx):
            assert all(not set(raw[j]) & set(raw[i]) for j in range(i) if j not in idx[:n])
        return [raw[t] for t in idx]+[g for i,g in enumerate(raw) if i not in idx]
    assert [raw[i] for i in (0,3,10)] == [(5,2),(11,9),(9,5)]
    assert len(raw)==37
    assert all(not {5,9} & set(raw[i]) for i in range(10) if i not in (0,3))
    assert all(not {11,9} & set(g) for g in raw[:3])
    swap = {5:9,9:5}
    suffix = [tuple(swap.get(v,v) for v in g) for i,g in enumerate(raw) if i not in (0,3,10)]
    seq = [(5,9),(5,2),(11,9)]+suffix
    return [(b,a) for a,b in seq] if dual else seq

def run(seq, x):
    for a,b in seq:
        if x>>a & 1 and not x>>b & 1:
            x ^= (1<<a)|(1<<b)
    return x

def rows(n,k):
    for S in combinations(range(n),k):
        yield sum(1<<i for i in S)

def extract(dual, triple):
    full = load(dual, triple)
    k = 7+dual
    z = (1 if dual else 8) if triple else (9 if dual else 5)
    # Keep the low path on physical wire z. Exchanging the output names
    # of a gate requires the same exchange on its strict suffix.
    for t,(a,b) in enumerate(full):
        if b!=z: continue
        ren = {a:z,z:a}
        full[t] = (z,a)
        full[t+1:] = [(ren.get(i,i),ren.get(j,j)) for i,j in full[t+1:]]
    assert len({run(full,x) for x in rows(15,k)})==1
    opened = [(i,b) for i,(a,b) in enumerate(full) if a==z]
    assert len(opened)==3 and all(b!=z for a,b in full)
    assert [i for i,b in opened[:2]]==([0,2] if dual or triple else [0,1])
    if dual and not triple: assert not set(full[1]) & set(full[2])
    def reindex(x): return x-int(x>z)
    label = tuple(reindex(b) for i,b in opened[:2])
    c = opened[2][0]-2
    w = reindex(opened[2][1])
    base = [(reindex(a),reindex(b)) for a,b in full if a!=z]
    assert len(base)==34 and all(0<=a<14 and 0<=b<14 and a!=b for a,b in base)
    pts = [run(base,x) for x in rows(14,k)]
    assert len(pts)==comb(14,k) and len(set(pts))==1
    target = pts[0]
    if triple:
        alt,a = label
        assert base[0][0]==a and c>=1
        b = base[0][1]
        second = [(a,alt)] + base[1:]
        assert all(run(second,x)==target for x in rows(14,k))
        label = (a,b,alt)
    test = sum(1<<i for i in label)
    count = bad = 0
    for x in rows(14,k-1):
        p = run(base[:c],x)
        failed = (p>>w)&1 or run(base[c:], p | (1<<w))!=target
        if x&test == test:
            assert not failed
            count+=1
        bad+=int(failed)
    assert count==comb(14-len(label), k-1-len(label)) and bad
    print('k',k,'ordinary',len(pts),'target',target,'deleted',z,'contacts',opened)
    print('triple' if triple else 'pair',label,'cut',c,'wire',w,'all pass',count,'failures outside',bad)
    for part in (base[:c],base[c:]):
        print(' '.join(f'{a}:{b}' for a,b in part))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    for triple in (False,True):
        for dual in (False,True):
            extract(dual, triple)
