"""Recover first-two-layer IDs by traversing colored components and verify all 8192 rows."""
from interface import wd,candidates,group
from shapes import parse,lengths
from collections import Counter
from functools import lru_cache
import sys,csv

@lru_cache(None)
def codebook():
    book={}
    for key,m,s,x,names in candidates():
        t=tuple(sorted(names.split('+')))
        assert t not in book
        book[t]=key
    return book

def forest(m,S):
    ports=[-2]*(2*m)
    for i,j in S:
        assert i<2*m and ports[i]==-2
        if j>=2*m:ports[i]=-1
        else:
            assert i//2!=j//2 and ports[j]==-2
            ports[i]=j;ports[j]=i
    visited=set()
    parts=[]
    def raw(a):return int(ports[a]==-1)
    def deg(i):return int(ports[2*i]>=0)+int(ports[2*i+1]>=0)
    for i in sorted(range(m),key=deg):
        if i in visited:continue
        if deg(i)==0:
            parts.append(f'i{raw(2*i)}{raw(2*i+1)}')
            visited.add(i)
            continue
        dest=2*i if ports[2*i]>=0 else 2*i+1
        start=dest;L=raw(start^1)
        c=''
        while True:
            assert dest//2 not in visited
            visited.add(dest//2);c+=str(dest%2)
            if ports[dest]<0:break
            dest=ports[dest]^1
            if dest==start:break
        v=''.join('1'if x=='0'else'0'for x in c[::-1])
        if dest==start:
            assert len(c)>1
            parts.append('c'+min(w[q:]+w[:q]for w in [c,v]for q in range(len(c))))
        else:
            R=raw(dest)
            b,l,r=min((c,L,R),(v,R,L))
            parts.append(f'p{b}.{l}{r}')
    assert len(visited)==m
    return tuple(sorted(parts))

def extract(net):
    depth=[0]*13
    label=[None]*13
    m=0;S=[]
    for a,b in net:
        d=max(depth[a],depth[b])+1
        if d==1:
            label[a],label[b]=2*m,2*m+1
            m+=1
        elif d==2:
            S.append((label[a],label[b]))
        depth[a]=depth[b]=d
    pairs=[tuple(sorted(2*m if e is None else e for e in g))for g in S]
    return codebook()[forest(m,pairs)]

@lru_cache(None)
def root():
    x=tuple(sum(((v>>i)&1)<<v for v in range(8192))for i in range(13))
    weight=sum(1<<v for v in range(8192) if v.bit_count()==6)
    return x,weight

def positive(net):
    assert len(net)==30
    x,weight=root()
    live=list(x)
    for i,j in net:
        assert 0<=i<13 and 0<=j<13 and i!=j
        a,b=live[i],live[j]
        assert weight&a&~b and weight&b&~a
        live[i],live[j]=a&b,a|b
    lo=0;hi=(1<<8192)-1;count=0;mask=0
    for i,b in enumerate(live):
        if b&weight:
            assert b&weight==weight
            hi&=b;count+=1;mask|=1<<i
        else:lo|=b
    assert count==6 and not lo&~hi
    return mask

def certify(key,raw):
    assert len(raw)==60
    net=parse(raw)
    assert extract(net)==key,key
    positive(net)
    L,H=lengths(net)
    assert L in (3,4) and H in (3,4)
    return str(L)+str(H)

def validate(path):
    book={k:(m,s,x) for k,m,s,x,_ in candidates()}
    for k,(m,s,x)in book.items():
        assert codebook()[forest(m,parse(s))]==k
    with path.open(encoding='utf-8-sig') as f:
        data=list(csv.DictReader(f,delimiter='\t'))
    assert len(data)==len(book) and [r['id']for r in data]==list(book)
    counts=Counter()
    joints=Counter()
    for row in data:
        key=row['id']
        m,s,x=book[key]
        assert int(row['cross'])==x
        if row['status']=='YES':
            assert certify(key,row['witness'])==row['sample_length']
            joints[m,len(s)//2,x]+=1
        else:
            assert row['witness']==row['sample_length']=='-'
            assert row['status']=='OPEN' or (row['status']=='NO' and row['proof']!='-')
        counts[m,min(2,x),row['status']]+=1
    for m in range(3,7):
        print("width",m,*[tuple(counts[m,x,s] for s in ('YES','NO','OPEN')) for x in range(3)])
    print("all",Counter(r['status']for r in data))
    for x in range(4):
        for m in range(3,7):
            print('widths',x,m,*[joints[m,n,x]for n in range(1,7)])

if __name__=='__main__':validate(wd/'handoff'/sys.argv[1])
