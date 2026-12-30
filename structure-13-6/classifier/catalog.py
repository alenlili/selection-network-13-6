"""Structural forms for optimal 13-input 6-selection networks.

compact and expand use no kernel graphs. family and children use the compiled
kernel counters, as do the numerical commands of atlas.py. All names use
the same original, low-first deletion rule. Each slot is zero based.
"""
from argparse import ArgumentParser
from itertools import islice
import json
import sys
from fields import (NAMES, FIELDS, SIZES, TOP, report, rebuild, peel, read, show, check,
                    normalized, contraction, require, next_state, number)
from generate import augment

TYPES=tuple(v for v in NAMES if v!='L3H3L4')

def expand(code):
    require(isinstance(code,(list,tuple)) and len(code)==3,'expected [type, kernel, slots]')
    name,b,ops=code
    require(name in TYPES and isinstance(b,str),'unknown type or missing base')
    g=read(b)
    require(type(ops) in (list,tuple) and all(type(v) in (list,tuple) for v in ops),'steps')
    result=rebuild(name,g,ops)
    require(peel(result)==(name,g,tuple(map(tuple,ops))),'noncanonical code')
    return result

def layers(name,base,stop=None):
    require(name in TYPES,'unknown type')
    s,path=FIELDS[name]
    require(len(base)==s[2] and not check(*s[:2],base) and normalized(s[0],base)==base,'kernel')
    if stop is None:stop=len(path)
    require(0<=stop<=len(path),'level')
    def visit(s,g,ops):
        d=len(ops)
        if d==stop:
            yield s,g,ops
            return
        p,e,h=path[d]
        require(s==p,'chain')
        child=next_state(p,e,h)
        for u,x,(_,marks) in augment(s,g,routes={s:((child,e,h),)},deleting=contraction):
            yield from visit(u,x,ops+(marks,))
    yield from visit(s,base,())

def traverse(name,i,j,stop):
    from atlas import open_index,restore_kernel
    s,rev=FIELDS[name]
    require(0<=i<=j<=SIZES[s],'half-open interval out of bounds')
    with open_index(s) as db:
        for b in range(i,j):
            seed=restore_kernel(db,s,b)
            for u,g,ops in layers(name,seed,stop):
                doc={'field':name,'kernel':[*s,b],'state':u,'slots':ops,'gates':show(g)}
                if len(ops)==len(rev):
                    require(u==TOP and peel(g)==(name,seed,ops),'forward check')
                    doc['id']=f'{number(name,b,ops):024x}'
                yield doc

def main():
    parser=ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='mode',required=True)
    for m in ['compact','expand','types']:sub.add_parser(m)
    for m in ['family','children']:
        q=sub.add_parser(m)
        q.add_argument('name',choices=TYPES)
        q.add_argument('start',type=int)
        q.add_argument('--end',type=int,help='exclusive, defaults to start+1')
        q.add_argument('--limit',type=int,default=1,help='maximum outputs, zero means all in this range')
    a=parser.parse_args()
    if a.mode=='types':
        for name in TYPES:
            s,path=FIELDS[name]
            print(name,*s,SIZES[s],len(path))
        return
    if a.mode in ('family','children'):
        require(a.limit>=0,'negative limit')
        rows=traverse(a.name,a.start,a.end if a.end is not None else a.start+1,
                      1 if a.mode=='children' else None)
        for row in islice(rows,a.limit or None):print(json.dumps(row,separators=(',',':')),flush=True)
        return
    for line in sys.stdin:
        try:
            if a.mode=='compact':out=json.dumps(report(read(line)),separators=(',',':'))
            else:out=show(expand(json.loads(line)))
        except (KeyError,TypeError,IndexError,ValueError) as ex:
            out=json.dumps({'invalid':str(ex)},ensure_ascii=True)
        print(out,flush=True)
if __name__=='__main__':main()
