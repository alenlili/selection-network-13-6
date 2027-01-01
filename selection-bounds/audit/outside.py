"""Independent exact port encoding, binary replay, contractions and insertions.
No production imports. Run python -B -u outside.py in this directory.
"""
from itertools import permutations, product, groupby, combinations
from collections import Counter,defaultdict
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parent
other=here.parent
work=other/'data/pool'
sup=other/'components'
old=here.parent/'data'

def lines(p):
    print(p.name,sha256(p.read_bytes()).hexdigest())
    return [tuple(tuple(map(int,s.split(':'))) for s in line.split()) for line in p.read_text().splitlines()]

def encode(n,g):
    # Equal-height vertices with at least one parent have unique input port pairs.
    # Anchor sources by height-refined descendant color, permute only ties.
    entries=[]
    outgoing=[[-1,-1] for _ in g]
    by_depth=defaultdict(list)
    row=[None]*n
    depth=[]
    for t,(a,b) in enumerate(g):
        assert a!=b and 0<=a<n and 0<=b<n
        ports=tuple(u for u in (row[a],row[b]) if u is not None)
        for v,p in ports:outgoing[v][p]=t
        entries.append(ports)
        d=1+max((depth[v] for v,p in ports),default=0)
        depth.append(d)
        by_depth[d].append(t)
        row[a],row[b]=(t,0),(t,1)
    assert all(v is not None for v in row)
    levels=list(by_depth[d] for d in range(1,max(depth)+1))
    col={-1:0}
    for h,layer in reversed(list(enumerate(levels,1))):
        sig={t:tuple(col[v] for v in outgoing[t]) for t in layer}
        code={a:i+64*h for i,a in enumerate(sorted(set(sig.values())))}
        for t in layer:col[t]=code[sig[t]]
    blocks=[tuple(permutations(z)) for _,z in groupby(sorted(levels[0],key=col.get),key=col.get)]
    best=None
    for perm in product(*blocks):
        index={t:i for i,t in enumerate((s for block in perm for s in block),1)}
        out=bytearray([len(index)])
        for layer in levels[1:]:
            for edge,t in sorted((sorted([2*index[v]+p for v,p in entries[t]]),t) for t in layer):
                index[t]=len(index)+1
                if len(edge)==1:out.append(0)
                out.extend(edge)
        if best is None or out<best:best=bytes(out);cnt=1
        elif out==best:cnt+=1
    return best,cnt<<len(levels[0]),len(levels)

@lru_cache(None)
def data(n,k=None):
    vs=[0]*n
    for r,w in enumerate(range(1<<n) if k is None else (i for i in range(1<<n) if i.bit_count()==k)):
        for i in range(n):
            if w>>i&1:vs[i]|=1<<r
    return vs,(1<<(r+1))-1

def play(x,g):
    y=x[:]
    for a,b in g:y[a],y[b]=y[a]&y[b],y[a]|y[b]
    return y

def verify(n,g):
    assert len(g)==3*n-9
    x,m=data(n)
    y=play(x,g)
    keep=sorted(range(n),key=lambda j:-y[j].bit_count())[:6]
    meet=m;other=0
    for i,v in enumerate(y):
        if i in keep:meet&=v
        else:other|=v
    assert not other&~meet
    return sorted(keep)

def drop(g):
    for miss in range(14):
        move=list(range(14))
        move[miss]=13
        if miss!=13:move[13]=miss
        z=[]
        for a,b in g:
            if move[b]==13:move[a],move[b]=move[b],move[a]
            elif move[a]!=13:z.append((move[a],move[b]))
        assert len(z)>=30
        if len(z)==30:yield tuple(z)

def splice(n,g,slots,chosen):
    # Stop at each selected wire just before its consumer. Delay that gate and
    # descendants until no reserved slot prevents its execution.
    cur=list(range(n))
    queue=[]
    pos=set(range(len(g)))
    for s in chosen:
        for t in sorted(pos):
            if s in cur:break
            a,b=g[t]
            if slots[cur[a]][2]!=t or slots[cur[b]][2]!=t:continue
            if cur[a] in chosen or cur[b] in chosen:continue
            queue.append((a,b))
            pos.remove(t)
            cur[a],cur[b]=n+2*t,n+2*t+1
        a=cur.index(s)
        queue.append((n,a))
        chosen=chosen[1:]
    return tuple(queue+[g[t] for t in sorted(pos)])

def scan(n,g,keep,generate=False,score=False):
    v,m=data(n,5)
    # Mark every edge by its birth (after d gates), physical wire, consumer.
    slots=[[0,i,len(g)] for i in range(n)]
    last=list(range(n))
    for t,(a,b) in enumerate(g):
        for j in a,b:
            slots[last[j]][2]=t
            last[j]=len(slots)
            slots.append([t+1,j,len(g)])
    size=len(slots)
    free=[set() for s in slots]
    values=[];ok=[]
    for i,(d,j,_) in enumerate(slots):
        # All downstream edges can never precede i. Propagate a dependence bit.
        active={j}
        for t in range(d,len(g)):
            a,b=g[t]
            if a in active or b in active:
                active.update((a,b))
                free[n+2*t].add(i)
                free[n+2*t+1].add(i)
        cols=play(v,g[:d])
        values.append(cols[j])
        cols[j]=m
        y=play(cols,g[d:])
        good=m^values[-1]
        for a in keep:good&=y[a]
        ok.append(good)
    free=[set(range(size))-{i}-p for i,p in enumerate(free)]
    count=0;results=[];loss=m.bit_count()
    failed=[m^(x|y) for x,y in zip(values,ok)]
    for i in range(size):
        for j in free[i]:
            tail=free[i]&free[j]
            count+=len(tail)
            if not score and (failed[i] or values[i]&failed[j]):continue
            waiting=values[i]&values[j]
            earlier=failed[i]|(values[i]&failed[j])
            for k in tail:
                err=earlier|(waiting&~ok[k])
                if score:loss=min(loss,err.bit_count())
                if not err:
                    assert generate
                    z=splice(n,g,slots,(i,j,k))
                    assert verify(n+1,z)==keep
                    results.append(encode(n+1,z)[0])
    return count,results,loss

def region(group):
    incidence=defaultdict(Counter)
    bottom={}
    for g in group:
        key,order,d=encode(14,g)
        if d==11:assert order==512
        c=0
        for z in drop(g):
            v=encode(13,z)[0]
            bottom[v]=z
            incidence[v][key]+=1
            c+=1
        if d==11:assert c==12
    degrees=[];allkeys=set()
    for v,z in bottom.items():
        n,out,_=scan(13,z,verify(13,z),True)
        assert set(incidence[v])<=set(out)
        if len(group)==3:
            assert set(incidence[v])==set(out)
            for k,mult in Counter(out).items():
                assert 512*mult==incidence[v][k]*encode(13,z)[1]
        allkeys.update(out)
        degrees.append((len(set(out)),len(out)))
    print('region roots',len(group),'bases',len(bottom),'adjacency and multiplicities',sorted(degrees),'union',len(allkeys))
    if len(group)==3:assert sorted(degrees)==[(1,1)]*3+[(3,3)]*2
    return allkeys

def run():
    unique={}
    for f,total in zip([old/'c0.txt',old/'c1.txt',work/'e146.txt',work/'e146b.txt',sup/'neighbors.txt'],[3,183,4422,4440,4445]):
        hist=Counter()
        for g in lines(f):
            key,aut,d=encode(14,g)
            keep=verify(14,g)
            if f.parent==work:assert keep==list(range(6))
            if key not in unique:hist[d]+=1;unique[key]=(g,keep)
        print('new by depth',sorted(hist.items()),'cumulative',len(unique))
        assert len(unique)==total
    example,=lines(sup/'example.txt')
    short,=lines(sup/'short.txt')
    for g,d,legal,loss in [(example,19,215648,1),(short,11,236544,5)]:
        assert encode(14,g)[2]==d and verify(14,g)==list(range(6))
        assert g in [t for t,_ in list(unique.values())[:4440]]
        assert scan(14,g,list(range(6)),score=True)==(legal,[],loss)
        print('depth',d,'legal',legal,'best loss',loss)
    small=lines(sup/'small.txt')
    u=region([short]);v=region([example]);w=region(small)
    assert short in small and len(u)==len(small)==3 and u==w and len(v)==27
    assert all(encode(14,g)[2]==11 for g in small)
    assert set(list(unique)[4440:])==(v|u)-set(list(unique)[:4440])
    assert len(v-set(list(unique)[:4440]))==3
    # The first 183 classes are scored separately in insert.py.
    count=0
    for i,(g,keep) in enumerate(list(unique.values())[183:],1):
        c,_,_=scan(14,g,keep)
        count+=c
        if i%500==0:print(i,count)
        if i==4257:assert count==935553456;print('pool',count);count=0
    assert count==1128416
    print('outside PASS',i,count,'total with first 183',count+935553456+40034432)
if __name__=='__main__':run()
