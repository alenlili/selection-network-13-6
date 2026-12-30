"""Low-first short codes. A selected kernel is an exact-length active selector."""
from collections import defaultdict
from pathlib import Path
from functools import cache
from itertools import islice
from argparse import ArgumentParser
from math import perm
import json
import sys
from lowcode import TOP, read, show, check, normalized, Slots, U, LEAVES, \
        require, contraction, ROUTES, children as lift
from address import address, representative
from route_address import rank_injection, injection

SIZES={(12,6,26):574968,(11,5,23):467030490,(11,6,23):467030490,
       (10,4,20):19170714789,(10,5,20):470602413,(10,6,20):19170714789,
       (10,5,21):1309248247344}
NAMES=('L4','L3U','L3L4','L3H4','L3L3U','L3H3U','L3L3L4','L3H3L4','L3H3H4','L3H3L3U','L3H3L3')


def tag(e,h):
    return 'U' if e==U else 'LH'[e]+str(h)


def next_state(p,e,h):
    n,k,m=p
    return (n,k,m+1) if e==U else (n+1,k+e,m+h)


def slot_count(p):
    return p[0]+2*p[2]


def define():
    t={}
    def visit(s,word,path):
        if s in SIZES:
            require(word not in t,'ambiguity in names')
            t[word]=s,tuple(reversed(path))
            if s[2]==3*s[0]-10:return
        for p,arcs in ROUTES.items():
            if p[0]<10: continue
            for q,e,h in arcs:
                if q==s:visit(p,word+tag(e,h),path+[(p,e,h)])
    visit(TOP,'',[])
    require(set(t)==set(NAMES),'route table')
    return t


FIELDS=define()


def width(name):
    s,path=FIELDS[name]
    total=SIZES[s]
    for p,e,h in path:total*=perm(slot_count(p),h)
    return total


OFFSETS={name:sum(width(v) for v in NAMES[:i]) for i,name in enumerate(NAMES)}
BOUND=sum(map(width,NAMES))


def peel(g):
    require(len(g)==30 and not check(13,6,g),'inactive top')
    s=TOP;g=normalized(13,g);word='';ops=[]
    while s not in SIZES or check(*s[:2],g):
        p,b,(e,marks)=contraction(*s[:2],g)
        require((s,e,len(marks)) in ROUTES[p],'missing edge')
        word+=tag(e,len(marks));ops.append(marks)
        s,g=p,b
    require(FIELDS[word][0]==s,'kernel')
    return word,g,tuple(reversed(ops))


def rebuild(name,g,ops):
    require(name in FIELDS,'field')
    s,path=FIELDS[name]
    require(len(g)==s[2] and not check(*s[:2],g) and normalized(s[0],g)==g,'active kernel')
    require(len(path)==len(ops),'wrong operation count')
    for (p,e,h),marks in zip(path,ops):
        marks=tuple(marks)
        require(s==p and len(marks)==h and all(type(x) is int for x in marks),'slot syntax')
        child=next_state(p,e,h)
        x=normalized(child[0],Slots(*s[:2],g,e).build(marks))
        require(contraction(*child[:2],x)==(s,g,(e,marks)),'noncanonical parent')
        s,g=child,x
    require(s==TOP,'wrong top')
    return g


def number(name,i,ops):
    s,path=FIELDS[name]
    require(type(i) is int and 0<=i<SIZES[s] and len(path)==len(ops),'range')
    for (p,e,h),marks in zip(path,ops):
        require(len(marks)==h,'arity')
        i=i*perm(slot_count(p),h)+rank_injection(slot_count(p),marks)
    return OFFSETS[name]+i


def parse(x):
    require(type(x) is int and 0<=x<BOUND,'out of range')
    name=max((v for v in NAMES if OFFSETS[v]<=x),key=OFFSETS.get)
    x-=OFFSETS[name]
    s,path=FIELDS[name]
    ops=[]
    for p,e,h in reversed(path):
        x,r=divmod(x,perm(slot_count(p),h))
        ops.append(injection(slot_count(p),h,r))
    require(x<SIZES[s],'base rank')
    return name,x,tuple(reversed(ops))


def report(g):
    name,b,ops=peel(g)
    require(rebuild(name,b,ops)==representative(address(g)),'roundtrip')
    return [name,show(b),ops]


def describe():
    for v in NAMES:print(v,*FIELDS[v][0],SIZES[FIELDS[v][0]],OFFSETS[v],width(v))
    print('space',BOUND,'bits',(BOUND-1).bit_length())


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='space':describe()
    else:
        for s in sys.stdin:print(json.dumps(report(read(s)),separators=(',',':')),flush=True)