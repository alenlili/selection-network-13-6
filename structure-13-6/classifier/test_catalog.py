"""Deterministic end-to-end checks of the published canonical forms."""
from pathlib import Path
from argparse import ArgumentParser
from itertools import groupby
from catalog import *
from fields import address,representative,parse,number,OFFSETS,BOUND,slot_count
from six import peel6,rebuild6
from codec import Slots
from paths import layer
from random import Random

def exhaustive(g):
    # All Boolean inputs, independently of the weight-k check in the codec.
    for x in range(8192):
        y=x
        for a,b in g:
            if (y>>a)&1 and not (y>>b)&1:y^=(1<<a)|(1<<b)
        require((y>>7)==63 if x.bit_count()>=6 else not (y&127),'exhaustive selector check')

def variants(g):
    r=Random(32949)
    rename=list(range(13));r.shuffle(rename)
    h=tuple((rename[a],rename[b]) for a,b in g)
    yield h
    h=list(h)
    for i in [0,2,9,16,24,29]:
        a,b=h[i]
        f=lambda z:b if z==a else (a if z==b else z)
        h[i:]=[(f(x),f(y)) for x,y in h[i:]]
    yield tuple(h)
    for j in range(80):
        i=r.randrange(29)
        if not set(h[i]).intersection(h[i+1]):h[i],h[i+1]=h[i+1],h[i]
    yield tuple(h)

def rejects(fn,*arg):
    try:fn(*arg)
    except (ValueError,TypeError,KeyError,IndexError):return
    raise ValueError('negative control accepted')

def exercise(w):
    x=int(w['id'],16)
    name,i,ops=parse(x);s,path=FIELDS[name]
    require([*s,i]==w['kernel'] and ops==tuple(map(tuple,w['slots'])) and
            name==w['field'] and number(name,i,ops)==x,'integer arithmetic')
    g=read(w['gates'])
    exhaustive(g)
    v,z,o=peel(g)
    require(v==name and o==ops and expand(report(g))==g and
            representative(address(g))==g and address(g)==int(w['layer_id'],16),'canonical form')
    for h in variants(g):require(peel(h)==(name,z,ops),'isomorphic input')
    a,b,t=peel6(g)
    require(rebuild6(a,b,t)==g,'six-wire roundtrip')
    rejects(expand,[name,show(z),ops[:-1]])
    rejects(expand,[name,show(z),((ops[0][0],)*len(ops[0]),)+ops[1:]])
    rejects(peel,g[:-1])
    rejects(rebuild6,a,b,t+((2,(0,1)),))
    # Verify the exact local generation transition at each of the ten branches.
    cur=z
    for (p,e,h),mrk in zip(path,ops):
        q=Slots(*p[:2],cur,e)
        require(mrk in q.candidates(h),'slot generator missed canonical edge')
        u=next_state(p,e,h)
        child=normalized(u[0],q.build(mrk))
        require(contraction(*u[:2],child)==(p,cur,(e,mrk)),'local parent')
        cur=child
    require(cur==g,'edge chain')
    print('verified',name,w['id'],flush=True)

def numeric(rows):
    from atlas import open_index,translate,one
    order=lambda w:tuple(w['kernel'][:3])
    for s,batch in groupby(sorted(rows,key=order,reverse=True),order):
        with open_index(s) as idx:
            for w in batch:
                _,payload=one(w['id'],'get')
                g=read(w['gates'])
                q=translate(idx,s,payload,True)
                require(json.loads(json.dumps(q))==w and translate(idx,s,g,False)==q,'numeric roundtrip')
                print('numbered',w['field'],flush=True)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--numeric',action='store_true')
    p.add_argument('--file',type=Path,default=Path(__file__).resolve().parent/'witnesses.jsonl')
    a=p.parse_args()
    rows=list(map(json.loads,a.file.read_text(encoding='ascii').splitlines()))
    require(tuple(w['field'] for w in rows)==TYPES and len({w['id'] for w in rows})==10,'type coverage')
    rejects(parse,-1);rejects(parse,BOUND)
    for w in rows:exercise(w)
    if a.numeric:numeric(rows)
    print('PASS',len(rows),'types','numeric' if a.numeric else 'local')
if __name__=='__main__':main()
