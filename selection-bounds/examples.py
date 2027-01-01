"""Small controls, numbering by hexadecimal digit. Low output first."""
from collections import Counter

def parse(s):
    assert len(s)%2==0
    return [(int(a,16),int(b,16)) for a,b in zip(s[::2],s[1::2])]

def check(n,k,s,minimum=None):
    gates=parse(s)
    assert all(a!=b and a<n and b<n for a,b in gates)
    initial=(1<<(1<<n))-1
    cols=[initial//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    layer=[0]*n
    starts=Counter()
    for a,b in gates:
        cols[a],cols[b]=cols[a]&cols[b],cols[a]|cols[b]
        x,y=layer[a],layer[b]
        if max(abs(x),abs(y))<=1:
            starts[''.join(sorted('XHL'[z] for z in (x,y)))]+=1
        d=max(abs(x),abs(y))+1
        layer[a],layer[b]=-d,d
    ones=sum(1<<i for i in range(1<<n) if i.bit_count()==k)
    assert all((v&ones) in (0,ones) for v in cols)
    inside=[i for i,v in enumerate(cols) if v&ones]
    assert len(inside)==k
    for i in inside:
        for j in range(n):
            if j not in inside: assert not cols[j]&~cols[i]
    if minimum is not None:
        assert cols[minimum]==1<<((1<<n)-1)
    print(n,k,len(gates),str(1<<n)+' rows','target',sum(1<<x for x in inside),'layers',dict(starts))
    return starts

def outlets(n,s):
    cols=[1]*n
    for a,b in parse(s):
        cols[a],cols[b]=cols[a]+cols[b],0
    return [(i,c) for i,c in enumerate(cols) if c]

def samples():
    # Six source comparators in a 14-wire optimum. Two original inputs begin later.
    n14='0123456789ab021312460416578a48285a253a5c789b39133d356956676b566c6d'
    a=check(14,7,n14)
    assert len(n14)==66 and a['XX']==6 and not any(a[s] for s in ('HX','LX','HL'))
    # d168.pool row 22. A 42-comparator halver with three minimum outlets.
    n16='bfd736ae80678bf01594169dcda19a45e624b4be06ab4723f382e4e5e1b1b2051312c104d201efd0f1f0'
    assert len(n16)==84
    for extra,want in [('',[(8,7),(9,8),(12,1)]),('89',[(8,15),(12,1)]),('898c',[(8,16)])]:
        t=n16+extra
        check(16,8,t,8 if len(extra)==4 else None)
        assert outlets(16,t)==want
        print('minimum outlets',want)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    samples()
