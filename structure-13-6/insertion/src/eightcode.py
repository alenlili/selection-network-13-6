"""Fully reduced canonical classifier. Every leaf uses eight wires."""
import sys
from pathlib import Path
from collections import defaultdict
from itertools import islice
from argparse import ArgumentParser
from contextlib import contextmanager
import json

from paths import check, lengths, read, show, remove, require
from codec import (OPT, RES, ALL, TOP, U, normalized, Slots, parent as basic,
                   splice, dumps)
from generate import TARGET, augment, parse_state

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(HERE.parent/'classes'))
from circuits import canonical, decode as realize
from fast import Engine, FastIndex

LEAVES = {s for s in OPT | RES if s[0]==8}
EXTENDED = {(10,4,21),(9,4,19),(9,4,20)}
EXTENDED |= {(9,k,m) for k in (3,6) for m in (15,16,17)}
STATES = ALL | EXTENDED
CATALOGUE = {(3,13):66214,(3,14):30890017,(3,15):2478641575,
             (4,14):1333686,(4,15):543070031,
             (5,13):66214,(5,14):30890017,(5,15):2478641575}
require({(8,k,m) for k,m in CATALOGUE}==LEAVES)


def source_inputs(g):
    used=set()
    for a,b in g:
        if a not in used and b not in used:
            yield a
            yield b
        used.update((a,b))


def single_zero(g):
    """Find any zero pin on these ten wires leaving at most 18 useful gates."""
    row=lengths(10,g)[0]
    for i in sorted(range(10),key=lambda j:(-row[j],j)):
        b,_=remove(10,g,0,i)
        if len(b)-len(check(9,4,b))<=18:
            return i
    return None


def contraction(n,k,g):
    s=n,k,len(g)
    if s not in EXTENDED and (s not in OPT or n==8):
        return basic(n,k,g)
    require(s in STATES,'unknown state')
    dead=check(n,k,g)
    if dead:
        require(s in EXTENDED,'inactive optimum')
        return splice(n,k,g,(U,dead[0]),STATES)
    if n==9 and k==4 and len(g)>18:
        raise ValueError('excess 9-line state must contain a uniform gate')
    rows=lengths(n,g)
    def best(e,minimum):
        longest=max(rows[e])
        return (e,rows[e].index(longest)) if longest>=minimum else None
    rule=None
    if s==(11,4,23):
        rule=best(0,3)
        if rule is None:
            for i in sorted(source_inputs(g)):
                b,_=remove(n,g,0,i)
                if single_zero(b) is not None:
                    rule=0,i
                    break
    elif s==(10,4,21):
        i=single_zero(g)
        if i is not None:rule=0,i
    elif n==9 and k in (3,6):
        rule=best(int(k==6),2)
    else:
        rule=best(0,3) or best(1,3)
    require(rule is not None,('no contraction',s))
    return splice(n,k,g,rule,STATES)


def routes():
    ext = defaultdict(list,{s:list(v) for s,v in TARGET.items()})
    def allow(child,e,h):
        n,k,m=child
        p=(n,k,m-1) if e==U else (n-1,k-e,m-h)
        require(p in STATES and child in STATES,(p,child))
        ext[p].append((child,e,h))
    for s in sorted(OPT):
        n,k,m=s
        if n==8:continue
        if s==(11,4,23):
            allow(s,0,2)
            allow(s,0,3)
        else:
            for e in (0,1):
                for h in range(3,6):
                    if (n-1,k-e,m-h) in STATES:
                        allow(s,e,h)
    for s in sorted(EXTENDED):
        n,k,m=s
        if (n,k,m-1) in STATES:
            allow(s,U,2)
        if n==10:
            for h in range(1,5):allow(s,0,h)
        elif k in (3,6):
            for h in range(2,m-12):allow(s,int(k==6),h)
    for p,items in ext.items():
        require(len(set(items))==len(items),('duplicate arc',p))
    return ext


ROUTES=routes()


def children(s,g,want=None):
    yield from augment(s,g,want,routes=ROUTES,deleting=contraction)


def descendants(s,g):
    if s==TOP:
        yield g
        return
    for u,h,op in children(s,g):
        yield from descendants(u,h)


def peel(n,k,g):
    g=normalized(n,g)
    ops=[]
    while True:
        step=contraction(n,k,g)
        if step is None:
            require((n,k,len(g)) in LEAVES,'unexpected leaf')
            return (n,k,len(g)),g,tuple(reversed(ops))
        s,b,op=step
        require(((n,k,len(g)),op[0],len(op[1])) in ROUTES[s],('missing reverse arc',s,op))
        ops.append(op)
        (n,k,_),g=s,b


@contextmanager
def library(k,m):
    require((k,m) in CATALOGUE,'leaf parameters')
    graph=HERE/'run'/f'e{k}-{m}.graph'
    exe=HERE.parent/'classes/run'/('counter.exe' if sys.platform=='win32' else 'counter')
    if exe.exists():
        with Engine(exe,graph) as engine:
            idx=FastIndex(engine)
            require(idx.total==CATALOGUE[k,m],'leaf catalogue size')
            yield idx
    else:
        from burnside import Graph
        from indexer import Index
        idx=Index(Graph(graph))
        require(idx.total==CATALOGUE[k,m],'leaf catalogue size')
        yield idx


def leaf(k,m,i):
    require(type(k) is int and type(m) is int and type(i) is int and (k,m) in CATALOGUE
            and 0<=i<CATALOGUE[k,m],'leaf id')
    with library(k,m) as idx:
        g=realize(8,idx.unrank(i))
    require(not check(8,k,g) and normalized(8,g)==g,'leaf validity')
    return g


def encode(n,k,g):
    (_,k,m),base,ops=peel(n,k,g)
    key=canonical(8,base)[0]
    with library(k,m) as idx: i=idx.rank(key)
    return k,m,i,ops


def rebuild(s,g,ops,top=True):
    require(type(ops) in (tuple,list),'operations')
    for raw in ops:
        require(type(raw) in (tuple,list) and len(raw)==2,'operation')
        e,slots=raw
        require(type(e) is int and e in (U,0,1) and type(slots) in (list,tuple)
                and all(type(x) is int for x in slots),'slot types')
        slots=tuple(slots)
        n,k,m=s
        u=(n,k,m+1) if e==U else (n+1,k+e,m+len(slots))
        require((u,e,len(slots)) in ROUTES.get(s,()),'reverse arc')
        child=normalized(u[0],Slots(n,k,g,e).build(slots))
        require(contraction(u[0],u[1],child)==(s,g,(e,slots)),'noncanonical operation')
        s,g=u,child
    require(not top or s==TOP,'incomplete code')
    return g


def decode(code,top=True):
    require(type(code) in (tuple,list) and len(code)==4,'four fields')
    k,m,i,ops=code
    return rebuild((8,k,m),leaf(k,m,i),ops,top)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['encode','decode','routes','leaf','children','family'])
    p.add_argument('--state',type=parse_state,default=TOP)
    p.add_argument('--base',type=parse_state)
    p.add_argument('--want',type=parse_state)
    p.add_argument('--limit',type=int,default=1)
    a=p.parse_args()
    if a.mode=='routes':
        for s,items in sorted(ROUTES.items()):print(s,items)
        return
    if a.mode in ('encode','decode'):
        for line in sys.stdin:
            if a.mode=='decode':print(show(decode(json.loads(line))),flush=True)
            else:
                g=read(line);n,k,m=a.state
                require(len(g)==m,'gate count')
                print(dumps(encode(n,k,g)),flush=True)
        return
    require(a.base is not None,'--base k,m,index')
    k,m,i=a.base
    s,g=(8,k,m),leaf(k,m,i)
    if a.mode=='leaf':print(show(g))
    elif a.mode=='children':
        for u,h,op in islice(children(s,g,a.want),a.limit):print(dumps((u,op,show(h))),flush=True)
    else:
        for h in islice(descendants(s,g),a.limit):print(show(h),flush=True)

if __name__=='__main__':main()
