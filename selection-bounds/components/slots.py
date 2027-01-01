"""Exact three-slot insertion test on named 14/6 tables, with minimum loss."""
from pathlib import Path
from math import comb
from collections import Counter
import sys, time
start=time.perf_counter()
root=Path(__file__).resolve().parent
def columns(weight):
    rows=[x for x in range(1<<14) if x.bit_count()==weight]
    assert len(rows)==comb(14,weight)
    return tuple(sum(1<<t for t,x in enumerate(rows) if x>>j&1) for j in range(14)), (1<<len(rows))-1
c6,m6=columns(6)
c5,m5=columns(5)
def insert(g):
    assert len(g)==33
    live=list(range(14))
    wires=list(range(14))
    # anc[s] is the set of slots forbidden AFTER s, including s itself.
    anc=[1<<i for i in range(14)]
    deps=[]
    a6=list(c6)
    val=list(c5)
    for i,j in g:
        assert 0<=i<14 and 0<=j<14 and i!=j
        a6[i],a6[j]=a6[i]&a6[j],a6[i]|a6[j]
        a,b=live[i],live[j]
        deps.append((a,b))
        x,y=val[a],val[b]
        k=len(val)
        val.extend((x&y,x|y))
        m=anc[a]|anc[b]
        anc.extend((m|(1<<k),m|(1<<(k+1))))
        wires.extend((i,j))
        live[i],live[j]=k,k+1
    assert all(x in (0,m6) for x in a6) and a6.count(m6)==6
    target=[i for i in range(14) if a6[i]]
    good=[0]*80
    for i in target:good[live[i]]=m5^val[live[i]]
    for t in reversed(range(33)):
        a,b=deps[t]
        x,y=val[a],val[b]
        v,w=good[14+2*t:16+2*t]
        good[a]=~x&((y&v)|(~y&w))
        good[b]=~y&((x&v)|(~x&w))
    best=m5.bit_count()+1
    count=ties=0
    opt=None
    bad=[m5^(v|a) for a,v in zip(good,val)]
    for a in range(80):
        free=((1<<80)-1)^anc[a]
        test=bad[a].bit_count()<=best
        for b in range(80):
            if not (free>>b)&1:continue
            more=free&~anc[b]
            count+=more.bit_count()
            if not (test and more):continue
            base=(bad[a]|(val[a]&bad[b])).bit_count()
            if base>best:continue
            rest=val[a]&val[b]
            while more:
                bit=more&-more
                more^=bit
                c=bit.bit_length()-1
                loss=base+(rest&~good[c]).bit_count()
                if loss<best:best,opt,ties=loss,(a,b,c),0
                ties+=int(loss==best)
    # Schedule one best triple independently, respecting all gate dependencies.
    done=set(range(14))
    ready=set()
    out=[]
    def produce(s):
        if s in done:return
        t=(s-14)//2
        a,b=deps[t]
        produce(a);produce(b)
        assert t not in ready
        ready.add(t);out.append(g[t])
        done.update([14+2*t,15+2*t])
    for s in opt:
        produce(s)
        assert not any(s in deps[t] for t in ready)
        out.append((14,wires[s]))
    for t in range(33):produce(14+2*t)
    assert len(out)==36
    # Independent direct replay from both weight layers.
    def wrong(cols,m,extra):
        y=list(cols)+[extra]
        for a,b in out:
            y[a],y[b]=y[a]&y[b],y[a]|y[b]
        bad=0
        for j in target:bad|=m^y[j]
        return bad.bit_count()
    assert wrong(c6,m6,0)==0 and wrong(c5,m5,m5)==best
    return count,best,ties,opt,target,out

def run(file,first=0,end=None):
    entries=file.read_text().splitlines()[first:end]
    total=0
    dist=Counter()
    best=3004
    for t,row in enumerate(entries,first+1):
        g=[tuple(map(int,w.split(':'))) for w in row.split()]
        n,b,v,opt,target,out=insert(g)
        total+=n;dist[b]+=1
        if b<best:
            best=b
            line=' '.join('%d:%d'%p for p in out)
            print('best',file.name,t,b,v,opt,target,line,flush=True)
        if b==0:raise SystemExit('WITNESS')
        if t%500==0:print('through',t,'elapsed',round(time.perf_counter()-start,2),flush=True)
    print('DONE',file.name,'rows',len(entries),'legal triples',total,
        'min loss frequencies',sorted(dist.items()),'seconds',round(time.perf_counter()-start,2),flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:
        run(Path(sys.argv[1]),*(int(x) for x in sys.argv[2:]))
    else:
        for i in (0,1):
            run(root/f'../data/c{i}.txt')
