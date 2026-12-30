"""Integer coordinates of recursive 8-to-13 selector codes.

Numeric syntax enumerates admissible parameter walks and distinct-slot choices.
Only addresses which pass the local canonical-parent tests name structures.
"""
from pathlib import Path
from functools import cache
from math import perm
from argparse import ArgumentParser
import sys,json

HERE=Path(__file__).resolve().parent
if not (HERE/'eightcode.py').is_file():
    local=HERE.parent/'insertion/src'
    sys.path.insert(0,str(local if local.is_dir() else HERE.parents[1]/'insertion/src'))
from eightcode import LEAVES, ROUTES, CATALOGUE, TOP, encode, decode, U, require, read, show
from address import address, representative

@cache
def entries(s):
    return sorted((p,e,h) for p,lst in ROUTES.items() for w,e,h in lst if w==s)


def atoms(s):
    return CATALOGUE[s[1:]] if s in LEAVES else 0


def slots(p):
    return p[0]+2*p[2]


@cache
def mass(s):
    return atoms(s)+sum(mass(p)*perm(slots(p),h) for p,e,h in entries(s))


def rank_injection(length,values):
    unused=list(range(length))
    z=0
    for x in values:
        require(type(x) is int and x in unused,'not an injection')
        z=z*len(unused)+unused.index(x)
        unused.remove(x)
    return z


def injection(length,h,z):
    require(0<=z<perm(length,h),'injection ordinal')
    unused=list(range(length));t=[]
    for j in range(h):
        a,z=divmod(z,perm(length-j-1,h-j-1))
        t.append(unused.pop(a))
    return tuple(t)


def pack(code):
    k,m,x,ops=code
    p=(8,k,m)
    require(type(x) is int and p in LEAVES and 0<=x<atoms(p),'leaf range')
    for e,marks in ops:
        n,k,m=p
        h=len(marks)
        s=(n,k,m+1) if e==U else (n+1,k+e,m+h)
        offset=atoms(s)
        for q,i,j in entries(s):
            if (q,i,j)==(p,e,h):break
            offset+=mass(q)*perm(slots(q),j)
        else:raise ValueError('route')
        x=offset+x*perm(slots(p),h)+rank_injection(slots(p),marks)
        p=s
    require(p==TOP and 0<=x<mass(TOP),'top')
    return x


def unpack(x):
    require(type(x) is int and 0<=x<mass(TOP),'outside row space')
    s=TOP;ops=[]
    while x>=atoms(s):
        x-=atoms(s)
        for p,e,h in entries(s):
            width=perm(slots(p),h)
            block=mass(p)*width
            if x<block:
                x,y=divmod(x,width)
                ops.append((e,injection(slots(p),h,y)))
                s=p
                break
            x-=block
        else:raise ArithmeticError('no interval')
    return s[1],s[2],x,tuple(reversed(ops))


def report(g):
    a=address(g)
    c=encode(13,6,g)
    z=pack(c)
    require(unpack(z)==c and decode(c)==representative(a),'round trip')
    return {'address':f'{a:032x}','route':str(z),'code':c,'gates':show(representative(a))}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['gates','address','route','code','space'])
    t=p.parse_args().mode
    if t=='space':
        print('route envelope',mass(TOP),'bits',(mass(TOP)-1).bit_length())
        for s in sorted(mass_cache_states(TOP)):
            print(*s,atoms(s),mass(s))
        return
    for raw in sys.stdin:
        try:
            if t=='gates':g=read(raw)
            elif t=='address':g=representative(int(raw.strip(),16))
            elif t=='route':g=decode(unpack(int(raw.strip())))
            else:g=decode(json.loads(raw))
            print(json.dumps(report(g),separators=(',',':')),flush=True)
        except (IndexError,KeyError,TypeError,ValueError) as ex:
            print(json.dumps({'invalid':str(ex)}),flush=True)


@cache
def mass_cache_states(s):
    return frozenset([s]).union(*(mass_cache_states(p) for p,e,h in entries(s)))


if __name__=='__main__':main()
