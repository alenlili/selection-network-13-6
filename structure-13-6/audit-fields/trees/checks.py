"""Boundary checks and source manifest. No dependence on the original audit programs."""
from queries import run,source,parse
from pathlib import Path
from struct import iter_unpack
from hashlib import sha256
from itertools import product
import re
def digest(p):
    h=sha256()
    with p.open('rb') as stream:
        for chunk in iter(lambda:stream.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def local():
    for j,(chain,tree,flip) in enumerate([([(0,1),(1,2),(2,3)],[(0,1),(2,3),(1,3)],(0,2)),
                            ([(0,1),(0,2),(0,3)],[(0,1),(2,3),(0,2)],(1,3))]):
        def apply(seq,row):
            x=list(row)
            for a,b in seq:x[a],x[b]=sorted((x[a],x[b]))
            return tuple(x)
        A={apply(chain,x) for x in product(range(2),repeat=4)}
        T={apply(tree,x) for x in product(range(2),repeat=4)}
        def exchange(x):
            y=list(x);a,b=flip;y[a],y[b]=y[b],y[a];return tuple(y)
        assert {exchange(x) for x in A}==A and {exchange(x) for x in T}==T
        assert T<=A
        print('local images',j,len(A),len(T))
def cross():
    def table(name,h):
        p=run/('cross-'+name+'.bin')
        assert digest(p)==h
        return (x for x, in iter_unpack('<I',p.read_bytes()))
    both=table('only','bd8a7c76319667747dd72de94e50cd0ccfc625163f1cb269d1398dae10d2fa98')
    low=table('unmarked','984d63d51fc3babcabd49fee273e3f6e4be2cb4ee670a2d2837175e2e929047c')
    a=b=n=0
    for x,y in zip(both,low,strict=True):
        assert 0<=x<=y
        a+=x;b+=y-x;n+=1
    assert (n,a,b)==(574968,9126038,80977621)
    print('cross by base',n,a,b)
def membership():
    assert digest(source/'high.graph')=='5d46c21fc9c8b6a0b78dcc0f08fc7ef24af7d260492c4ce13fac4376e12b7f44'
    assert digest(source/'low.graph')=='f5d06c9995eeb6e5bf551daaf50bca80ad336b8806fe3ea845c6d08bfe56ad0b'
    assert digest(Path('../../classes/run/star.bin'))=='b78c573b3a547600a6e189be06702d2a1e698f39cecfdd6eccfa330be8becde3'
    assert Path('low.log').read_text().splitlines()==(run/'minimum.log').read_text().splitlines()
    assert [len(list(parse(name))) for name in ['rows','rows-marked','rows-min','third']]==[164,109,5,951]
    assert all(v>0 for name in ['rows','rows-marked','rows-min','third'] for _,_,_,v in parse(name))
    print('graphs, packed data and source logs verified')
if __name__=='__main__':local();cross();membership()

