"""Deficit placements, exhaustive binary upper witnesses and route cross-checks."""
import hashlib
from collections import Counter
from itertools import combinations
from pathlib import Path
HERE=Path(__file__).resolve().parent
REF=HERE.parents[1]/'select14'
def norm(a,b):
    return '+'+min(a,b)+max(a,b)

def decode(s):
    def parse():
        t=next(it)
        if t=='+':return norm(parse(),parse())
        assert t in ('*','I')
        return t
    it=iter(s)
    a,b=parse(),parse()
    assert next(it,None) is None
    return min(a,b)+max(a,b)

def forests():
    # Two perfect depth-3 trees stored under heap positions 2 and 3.
    # At depth 2: I costs one vacancy, * costs two. A * at depth 3 costs one.
    allpairs=Counter()
    reps={}
    for defects in [*combinations(range(8,32),2),*((i,) for i in range(8,16))]:
        if len(defects)==2 and (defects[1]//2==defects[0] or
                                defects[1]>=16 and defects[1]^1==defects[0]):continue
        I=set(range(16,32))
        star=set()
        for x in defects:
            if x<16:
                I.difference_update({2*x,2*x+1})
                (I if len(defects)==2 else star).add(x)
            else:
                I.remove(x);star.add(x)
        assert len(I)==14
        def shape(i):
            if i in I:return 'I'
            if i in star:return '*'
            assert i<16
            return norm(shape(i*2),shape(i*2+1))
        a,b=shape(2),shape(3)
        if any('*' not in t and t.count('I')<=6 for t in [a,b]):continue
        sig=min(a,b)+max(a,b)
        allpairs[sig]+=1
        reps[sig]=(sum(1<<x for x in I),sum(1<<x for x in star))
    expected={name:decode(s) for name,s in map(str.split,(REF/'runs/shapes.txt').read_text().splitlines())}
    assert len(expected)==len(set(expected.values()))==8 and set(expected.values())==set(reps)
    import io
    with io.StringIO() as f:
        for name,key in expected.items():
            print(name,*reps[key],file=f)
            print(name,'placements',allpairs[key],key)
        assert f.getvalue().splitlines()==(HERE/'masks.txt').read_text('ascii').splitlines()
    print('valid ordered placements',sum(allpairs.values()),'unordered forests',len(reps))

def gates(t):
    g=[tuple(map(int,q.split(':'))) for q in t.split()]
    assert len(g)==33 and all(0<=i<14 and 0<=j<14 and i!=j for i,j in g)
    return g

def stats(g):
    # Take the 14 scenarios where input i is the unique minimum.
    dest=[]
    union=set()
    for i in range(14):
        v=[int(k!=i) for k in range(14)]
        for t,(a,b) in enumerate(g):
            if not v[a] or not v[b]:union.add(t)
            v[a],v[b]=min(v[a],v[b]),max(v[a],v[b])
        dest.append(v.index(0))
    return Counter(dest),len(union)

def verify(g):
    selected={0,1,2,3,4,9}
    groups=[{j} for j in range(14)]
    last=None
    for i,(a,b) in enumerate(g):
        if groups[a] and groups[b]:last=(i,len(groups[a]),len(groups[b]))
        groups[a]|=groups[b];groups[b]=set()
    histogram={i:len(G) for i,G in enumerate(groups) if G}
    assert histogram==stats(g)[0] and not selected&histogram.keys()
    for r in range(1<<14):
        v=[r>>i&1 for i in range(14)]
        for a,b in g:v[a],v[b]=v[a]&v[b],v[a]|v[b]
        assert sum(v[i] for i in selected)==min(6,r.bit_count())
        assert any(v[i]==min(v) for i in histogram)
        for j,sub in enumerate(groups):
            if any(not r>>k&1 for k in sub):assert not v[j]
    print('all 16384 OK',len(g),'R multiplicities',histogram,'last merge',last)
    return histogram
def main():
    for line in (REF/'handoff/V2-V3-SHA256.txt').read_text().splitlines():
        h,file=line.split()
        assert hashlib.sha256((REF/file).read_bytes()).hexdigest()==h
    print('input hashes OK')
    forests()
    c=Counter()
    for i in range(2):
        rows=(REF/f'runs/c{i}.txt').read_text().splitlines()
        cases=Counter()
        for text in rows:
            R,u=stats(gates(text))
            c[len(R)]+=1
            cases[len(R),u]+=1
        print('V2',i,'(r, union)',sorted(cases.items()))
    assert c=={3:37,4:146}
    g=gates((REF/'runs/c0.txt').read_text().splitlines()[1])
    assert verify(g)=={6:5,10:1,13:8}
    assert verify(g+[(6,10)])=={6:6,13:8}
    assert verify(g+[(6,10),(6,13)])=={6:14}
if __name__=='__main__':
    main()
