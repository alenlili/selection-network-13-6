"""Low-first version of the 8-wire recursion. Never change the old code in place.

Valid full networks have a pure low path of length 3 or 4. Below the first
step use exactly the audited 8-wire construction path, including erasures.
"""
from collections import defaultdict
from pathlib import Path
from functools import cache
from itertools import islice
from argparse import ArgumentParser
import json
import sys

HERE=Path(__file__).resolve().parent
if not (HERE/'eightcode.py').is_file():
    local=HERE.parent/'insertion/src'
    sys.path.insert(0,str(local if local.is_dir() else HERE.parents[1]/'insertion/src'))
import eightcode as base
from eightcode import LEAVES, CATALOGUE, TOP, require, read, show
from codec import splice, lengths, normalized, check, Slots, U
from generate import augment


def table():
    todo=[TOP]
    seen=set()
    routes=defaultdict(list)
    while todo:
        s=todo.pop()
        if s in seen:continue
        seen.add(s)
        for p,row in base.ROUTES.items():
            for w,e,h in row:
                if w==s and (w!=TOP or e==0):
                    routes[p].append((w,e,h))
                    todo.append(p)
    return {s:tuple(sorted(row)) for s,row in routes.items()},frozenset(seen)


ROUTES,STATES=table()
require(len(STATES)==29 and sum(map(len,ROUTES.values()))==73,'route table')
require(LEAVES<=STATES and all(s not in STATES for s in [(12,5,27),(11,4,23),(10,4,21)]),
        'unexpected support')


def contraction(n,k,g):
    s=n,k,len(g)
    require(s in STATES,'state')
    if s!=TOP:return base.contraction(n,k,g)
    require(not check(n,k,g),'inactive top')
    a=lengths(n,g)[0]
    m=max(a)
    require(m in (3,4),'low-path bound')
    return splice(n,k,g,(0,a.index(m)),STATES)


def encode(n,k,g):
    require((n,k,len(g))==TOP,'top only')
    # Endpoint and weight check before normalization.
    require(not check(n,k,g),'inactive top')
    p,b,op=contraction(n,k,normalized(n,g))
    x,y,i,ops=base.encode(p[0],p[1],b)
    return x,y,i,ops+(op,)


def split(code):
    require(type(code) in (tuple,list) and len(code)==4,'four fields')
    k,m,i,ops=code
    require(type(ops) in (tuple,list) and ops,'missing operations')
    s=(8,k,m)
    require(type(k) is int and type(m) is int and type(i) is int and
            s in LEAVES and 0<=i<CATALOGUE[k,m],'leaf syntax')
    todo=[]
    for step in ops:
        require(type(step) in (tuple,list) and len(step)==2,'operation syntax')
        e,v=step
        require(type(e) is int and type(v) in (tuple,list) and all(type(x) is int for x in v),
                'slot types')
        n,t,b=s
        u=(n,t,b+1) if e==U else (n+1,t+e,b+len(v))
        require((u,e,len(v)) in ROUTES.get(s,()),'parameter transition')
        require(len(set(v))==len(v) and all(0<=x<n+2*b for x in v),'slot injection')
        todo.append((s,u,e,tuple(v)))
        s=u
    require(s==TOP,'incomplete code')
    return todo


def decode(code):
    todo=split(code)
    k,m,i,_=code
    g=base.leaf(k,m,i)
    for p,u,e,v in todo:
        n,t,_=p
        child=normalized(u[0],Slots(n,t,g,e).build(v))
        require(contraction(u[0],u[1],child)==(p,g,(e,v)),'noncanonical parent')
        g=child
    return g


def children(s,g,want=None):
    require(s in STATES,'state')
    yield from augment(s,g,want,routes=ROUTES,deleting=contraction)


def descendants(s,g):
    if s==TOP:
        yield g
        return
    for u,h,op in children(s,g):
        yield from descendants(u,h)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['encode','decode','routes','children','family'])
    p.add_argument('--base',type=base.parse_state,help='k,m,index')
    p.add_argument('--limit',type=int,default=1)
    a=p.parse_args()
    if a.mode=='routes':
        for s in sorted(STATES,reverse=True):
            print(s,sorted((e,h,p) for p,row in ROUTES.items() for t,e,h in row if t==s))
        return
    if a.mode in ('encode','decode'):
        for line in sys.stdin:
            try:
                if a.mode=='decode':print(show(decode(json.loads(line))),flush=True)
                else:print(json.dumps(encode(13,6,read(line)),separators=(',',':')),flush=True)
            except (ValueError,TypeError,IndexError,KeyError) as ex:
                print('INVALID',ex,flush=True)
        return
    require(a.base and a.limit>=0,'--base k,m,index and nonnegative --limit required')
    k,m,i=a.base
    s=(8,k,m);g=base.leaf(k,m,i)
    if a.mode=='children':
        for u,h,step in islice(children(s,g),a.limit):
            print(json.dumps([u,step,show(h)]),flush=True)
    else:
        for h in islice(descendants(s,g),a.limit):
            print(show(h),flush=True)


if __name__=='__main__':main()
