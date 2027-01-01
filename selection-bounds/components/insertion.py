"""Exact success test over all acyclic three-slot choices. No network search."""
from collections import Counter
from pathlib import Path
from time import perf_counter
import sys
import verify
from verify import root,prior,parse,canonical,text

from audit_components import drops,choices
from circuits import select

from slots import c5,m5,insert

def test_slots(g,outputs):
    alive=list(range(14))
    forbid=[1<<i for i in range(14)]
    val=list(c5);dep=[]
    for i,j in g:
        a,b=alive[i],alive[j]
        dep.append((a,b))
        k=len(val)
        m=forbid[a]|forbid[b]
        forbid.extend((m|(1<<k),m|(1<<(k+1))))
        val.extend((val[a]&val[b],val[a]|val[b]))
        alive[i],alive[j]=k,k+1
    # A first zero at slot s must send the released one to an accepted terminal.
    good=[0]*80
    for i in outputs:good[alive[i]]=m5^val[alive[i]]
    for t in reversed(range(33)):
        a,b=dep[t];x,y=val[a],val[b]
        lo,hi=good[14+2*t:16+2*t]
        good[a]=~x&((y&lo)|(~y&hi))
        good[b]=~y&((x&lo)|(~x&hi))
    bad=[m5^(v|k) for v,k in zip(val,good)]
    full=(1<<80)-1
    avail=[full^b for b in forbid]
    total=0
    for a in range(80):
        left=avail[a]
        # Count even triples whose first or second contacts have already failed.
        total+=sum((left&avail[b]).bit_count() for b in range(80) if left>>b&1)
    cache={}
    tested=0
    for a in range(80):
        if bad[a]:continue
        left=avail[a]
        for b in range(80):
            if not (left>>b)&1 or val[a]&bad[b]:continue
            rem=val[a]&val[b]
            opts=left&avail[b]
            tested+=opts.bit_count()
            while opts:
                c=(opts&-opts).bit_length()-1
                fail=rem&~good[c]
                if not fail:return total,tested,(a,b,c)
                # One offending row discards every final slot that fails on it.
                idx=(fail&-fail).bit_length()-1
                mask=cache.get(idx)
                if mask is None:
                    mask=sum(1<<j for j,v in enumerate(good) if (v>>idx)&1)
                    cache[idx]=mask
                opts&=mask
    return total,tested,None

def neighborhood(g):
    first=canonical(14,g)[0]
    bases={}
    for b in drops(g):bases.setdefault(canonical(13,b)[0],b)
    top={}
    for b in bases.values():
        for net in choices(b):
            select(14,6,net)
            top.setdefault(canonical(14,net)[0],net)
    assert first in top
    return bases,top

def neighborhood_pool(vals):
    # Compare only equal exact invariants. Canonicalize each corresponding pair.
    f,r={},{}
    bytag={}
    for name,num,d,out,g in vals:bytag.setdefault(verify.tags(g,f,r),[]).append(g)
    additional={}
    for file in ['example','short']:
        g=parse((root/(file+'.txt')).read_text())
        bases,top=neighborhood(g)
        fresh=0
        total=0
        for key,net in top.items():
            t=verify.tags(net,f,r)
            exists=any(canonical(14,z)[0]==key for z in bytag.get(t,[]))
            if not exists:
                additional[key]=net
                fresh+=1
            output=select(14,6,net)
            n,k,w=test_slots(net,output)
            if w is not None:
                reproduce(net)
            total+=n
        print(file,'bases',len(bases),'one-hop including seed',len(top),'new vs files',fresh,'triples',total,flush=True)
    print('additional distinct',len(additional),flush=True)
    return list(additional.values())

def reproduce(g):
    c,b,v,opt,target,out=insert(g)
    assert b==0
    print('WITNESS',target,opt,text(out),flush=True)
    (root/'success.txt').write_text(text(out)+'\n',encoding='ascii')
    raise SystemExit(2)

def run(vals):
    start=perf_counter()
    total=checked=0
    hist=Counter()
    for i,(source,num,d,target,g) in enumerate(vals,1):
        n,m,s=test_slots(g,target)
        if s is not None:reproduce(g)
        hist[d]+=n;total+=n;checked+=m
        if i%500==0: print('through',i,total,'elapsed',round(perf_counter()-start,3),flush=True)
    print('DONE files',len(vals),'legal triples',total,'requiring last slot',checked,'by depth',sorted(hist.items()),'seconds',round(perf_counter()-start,3),flush=True)
if __name__=='__main__':
    t=perf_counter()
    for file in ['example','short']:
        g=parse((root/(file+'.txt')).read_text())
        n,k,w=test_slots(g,range(6))
        c,b,v,opt,target,out=insert(g)
        assert c==n and b and w is None
        print(file,n,'best',b,flush=True)
    vals=verify.scan()
    if len(sys.argv)>1:
        run(vals[int(sys.argv[1]):int(sys.argv[2])])
    else:
        more=neighborhood_pool(vals)
        if more:(root/'neighbors.txt').write_text(''.join(text(z)+'\n' for z in more),encoding='ascii')
        run(vals[183:])
    print('elapsed',round(perf_counter()-t,3),flush=True)
