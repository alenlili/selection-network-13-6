"""Certify distinct 14/6 selectors from existing files by exact tuple invariants."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import sys
root=Path(__file__).resolve().parent
prior=root/'../data'

from circuits import canonical
files=[prior/'c0.txt',prior/'c1.txt',root/'../data/pool/e146.txt',root/'../data/pool/e146b.txt']
def parse(line):
    net=tuple(tuple(map(int,x.split(':'))) for x in line.split())
    assert len(net)==33 and all(0<=a<14 and 0<=b<14 and a!=b for a,b in net)
    return net

def levels(g):
    d=[0]*14
    for a,b in g:d[a]=d[b]=1+max(d[a],d[b])
    return max(d)

def tags(g,forward,backward):
    # Intern tuple keys exactly. The same dictionaries are shared across all graphs.
    f=[0]*14
    u=[]
    for i,j in g:
        pair=tuple(sorted((f[i],f[j])))
        c=forward.setdefault(pair,len(forward)+1)
        u.append(c)
        f[i],f[j]=2*c,2*c+1
    b=[0]*14
    r=[]
    for i,j in reversed(g):
        c=backward.setdefault((b[i],b[j]),len(backward)+1)
        b[i]=b[j]=c
        r.append(c)
    return tuple(sorted(zip(u,reversed(r))))

def cube():
    n=1<<14
    m=(1<<n)-1
    x=[m//((1<<(1<<j))+1)<<(1<<j) for j in range(14)]
    six=sum(1<<i for i in range(n) if i.bit_count()==6)
    return x,six

def test(g,x,six):
    y=x[:]
    for a,b in g:y[a],y[b]=y[a]&y[b],y[a]|y[b]
    target=tuple(i for i,t in enumerate(y) if t&six)
    assert len(target)==6
    for a in target:
        for b in range(14):
            if b not in target:assert not (y[b]&~y[a])
    return target

def scan():
    x,six=cube()
    f,r={},{}
    ids={}
    unique=[]
    fallback={}
    for file in files:
        hist=Counter()
        lines=file.read_text().splitlines()
        for num,line in enumerate(lines,1):
            g=parse(line)
            target=test(g,x,six)
            key=tags(g,f,r)
            d=levels(g)
            if key in ids:
                if key not in fallback:fallback[key]={canonical(14,unique[ids[key]][4])[0]}
                iso=canonical(14,g)[0]
                new=iso not in fallback[key]
                fallback[key].add(iso)
            else:
                ids[key]=len(unique)
                new=True
            if new:
                unique.append((file.stem,num,d,target,g))
                hist[d]+=1
            if file.parent!=prior:assert target==tuple(range(6))
        print(file.name,len(lines),'new classes',sum(hist.values()),sorted(hist.items()),'sha256',sha256(file.read_bytes()).hexdigest())
    assert len(unique)>=4400
    return unique

def scalar(g):
    for word in range(1<<14):
        row=[(word>>i)&1 for i in range(14)]
        for a,b in g:
            if row[a]>row[b]:row[a],row[b]=row[b],row[a]
        assert min(row[:6])>=max(row[6:]) and sum(row)==word.bit_count()
def text(g):return ' '.join('%d:%d'%e for e in g)
if __name__=='__main__':
    t=perf_counter()
    vals=scan()
    print('distinct classes',len(vals))
    old=[x for x in vals if x[0] in ('c0','c1')]
    assert len(old)==183 and {x[2] for x in old}==set(range(14,19))
    print('outside both by invariant and exact fallback',len(vals)-len(old))
    shallow=min(vals,key=lambda v:v[2])
    for name,record in [('example',next(x for x in vals if x[:2]==('e146',17))),('short',shallow)]:
        src,n,d,out,g=record
        assert d not in [x[2] for x in old]
        scalar(g)
        if name=='short':
            fn=root/(name+'.txt')
            if not fn.is_file():fn.write_text(text(g)+'\n',encoding='ascii')
        assert parse((root/(name+'.txt')).read_text())==g
        print(name,'from',src,n,'depth',d,'scalar cube verified',text(g))
    print('seconds',round(perf_counter()-t,3))
