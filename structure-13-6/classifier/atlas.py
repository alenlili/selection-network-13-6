"""95-bit sparse coordinates of optimal 13-wire 6-selectors.

Build the counters before requesting a numerical rank. The local, arithmetic-
free form of the same classification is available via fields.py.
"""
from pathlib import Path
from contextlib import contextmanager
from argparse import ArgumentParser
from itertools import groupby
import json
import sys

from fields import (NAMES, FIELDS, SIZES, BOUND, describe, parse, number, peel,
                    rebuild, read, show, require, address, representative)
from address import CLASSES
from seeds import SeedEngine
from fast import FastIndex
from circuits import canonical, decode, select

HERE=Path(__file__).resolve().parent
PACKAGED=(HERE.parent/'kernels').is_dir()
TOOLS=HERE.parent if PACKAGED else HERE.parents[1]
BUILD=HERE.parent/'build' if PACKAGED else HERE.parent/'run'
EXT='.exe' if sys.platform=='win32' else ''


def resource(s):
    n,k,m=s
    if s==(10,5,21):
        return BUILD/('count10'+EXT),(TOOLS/'kernels/quick10.bin' if PACKAGED else BUILD/'quick10.bin')
    exe=CLASSES/'run'/('counter'+EXT)
    if n==12:
        return exe,CLASSES/'half12.graph' if PACKAGED else TOOLS.parent/'delivery/classes/half12.graph'
    graph=f'u{n}_{min(k,n-k)}.graph'
    return exe,(TOOLS/'kernels'/graph if PACKAGED else TOOLS/'kernels/run'/graph)


@contextmanager
def open_index(s):
    exe,graph=resource(s)
    with SeedEngine(exe,graph) as db:
        n,k,m=s
        require((db.n,db.k,db.m)==(n,min(k,n-k),m),'kernel graph parameters')
        db.dual=(db.k!=k);db.k=k
        idx=FastIndex(db)
        require(idx.total==SIZES[s],'catalogue mismatch')
        yield idx


def restore_kernel(idx,s,i):
    require(type(i) is int and 0<=i<SIZES[s],'kernel number')
    code=idx.unrank(i);g=decode(s[0],code)
    select(s[0],s[1],g)
    require(canonical(s[0],g)[0]==code and idx.rank(code)==i,'kernel rank')
    return g


def translate(idx,s,payload,back):
    if back:
        name,i,ops=parse(payload)
        kernel=restore_kernel(idx,s,i)
        g=rebuild(name,kernel,ops)
        require(peel(g)==(name,kernel,ops),'unpack')
    else:
        g=payload
        name,kernel,ops=peel(g)
        i=idx.rank(canonical(s[0],kernel)[0])
        require(restore_kernel(idx,s,i)==kernel,'rank')
    x=number(name,i,ops)
    require(parse(x)==(name,i,ops) and (not back or payload==x),'numeric conversion')
    g2=representative(address(g))
    require(rebuild(name,kernel,ops)==g2,'semantic round trip')
    return {'id':f'{x:024x}','field':name,'kernel':[*s,i],
            'slots':ops,'gates':show(g2),'layer_id':f'{address(g2):032x}'}


def one(line,mode):
    if mode=='get':
        key=line.strip().lower()
        require(len(key)==24 and set(key)<=set('0123456789abcdef'),'24 hex digits')
        z=int(key,16)
        return FIELDS[parse(z)[0]][0],z
    g=read(line) if mode=='number' else representative(int(line.strip(),16))
    return FIELDS[peel(g)[0]][0],g


def queries(mode,lines):
    with_error=(TypeError,IndexError,KeyError,ValueError)
    def read_all():
        for line in lines:
            try:yield one(line,mode)
            except with_error as exc:yield None,{'invalid':str(exc)}
    for s,run in groupby(read_all(),key=lambda z:z[0]):
        if s is None:
            for _,err in run:yield err
            continue
        with open_index(s) as idx:
            for _,data in run:
                try:yield translate(idx,s,data,mode=='get')
                except with_error as exc:yield {'invalid':str(exc)}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['number','get','layer','space'])
    a=p.parse_args()
    if a.mode=='space':describe();return
    for out in queries(a.mode,sys.stdin):
        print(json.dumps(out,separators=(',',':')),flush=True)


if __name__=='__main__':main()