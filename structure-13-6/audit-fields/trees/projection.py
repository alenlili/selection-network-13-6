"""Project the anchored matching logs by building real dependencies before taking orbits."""
from collections import defaultdict,Counter
from itertools import permutations,product
from functools import lru_cache
from pathlib import Path
from queries import parse,verify,run

def prefix(j,rows,kind):
    # Order the outside sources first. Ports of gate i are 2*i+1,2*i+2.
    m=j+(1 if kind=='chain' else 2); row=[(0,0)]*m;depth=[1]*m
    edge={x:x-6 for x in range(7,7+2*j)}
    def append(x,y):
        level=1+max(depth[(p-1)//2] if p else 0 for p in (x,y))
        lo=2*len(row)+1;row.append((x,y));depth.append(level)
        return lo,lo+1
    a=2*j+1;b=a+2
    if kind=='chain':
        edge[1]=a
        edge[3],right=append(a+1,0)
        edge[5],edge[6]=append(right,0)
    elif kind=='high':
        edge[1],edge[5]=a,b
        edge[3],edge[6]=append(a+1,b+1)
    else:
        edge[2],edge[6]=a+1,b+1
        edge[5],edge[4]=append(a,b)
    edge[0]=0
    pos=2*j+7
    for block in rows:
        for x,y in block:
            edge[pos],edge[pos+1]=append(edge[x],edge[y]);pos+=2
    return m,tuple((i,*p) for i,p in enumerate(row) if depth[i]==2),tuple(
        (i,*p) for i,p in enumerate(row) if len(rows)==2 and depth[i]==3)

@lru_cache(None)
def second(m,s):
    best=None;keep=[]
    for a in permutations(range(m)):
        mapping=[0]+[2*x+side for x in a for side in (1,2)]
        cur=tuple(tuple(sorted((mapping[x],mapping[y]))) for _,x,y in s)
        code=tuple(sorted(cur))
        if best is None or code<best:best=code;keep=[]
        if code==best:
            pos=code.index(cur[0])
            names=dict(enumerate(mapping))
            for (idx,x,y),q in zip(s,cur):
                gate=m+code.index(q)
                names[2*idx+1]=2*gate+1;names[2*idx+2]=2*gate+2
            keep.append((pos,names))
    return best,keep

def normalize(j,rows,kind='high'):
    m,s,t=prefix(j,rows,kind)
    a,labels=second(m,s)
    best=None;positions=set()
    for pos,names in labels:
        b=tuple(sorted(tuple(sorted((names[x],names[y]))) for _,x,y in t))
        if best is None or b<best:best=b;positions=set()
        if b==best:positions.add(pos)
    assert positions
    return (m,a,best),tuple(sorted(positions))

def coarse():
    old=Counter(); groups=Counter()
    for j,_,rows,v in parse('rows'):
        shape,_=normalize(j,rows,'chain')
        old[shape]+=v
    for (m,s,_),v in old.items():
        pairs=[(a,b) for a,b in s if a and not a%2 and not b%2]
        d=sum((a-1,b-1) in s for a,b in pairs)
        groups[m+1,len(pairs)+1,d]+=v
    assert len(old)==46
    ans=0
    for m,b in sorted(set(p[:2] for p in groups)):
        w={1:[12],2:([0,12] if m==4 else [6,9]),3:[4,4,8]}[b]
        assert all((d*w[d-1] if d else 0)+(2*(b-d)*w[d] if d<b else 0)<=24 for d in range(b+1))
        q=[groups[m,b,i] for i in range(b)]
        z=(sum(a*c for a,c in zip(q,w))+23)//24
        ans+=z;print('coarse',m,b,q,w,z)
    assert ans==101419125;print('chain shapes',len(old),'coarse',ans)

def high(key):
    sets=defaultdict(Counter);refined={};parts=Counter(); parents={}
    for j,total,rows,v in parse(key):
        value,pos=normalize(j,rows)
        assert refined.setdefault(value[:2],len(rows))==len(rows)
        sets[value][pos]+=v
        parts[j,rows[0]]+=v
        assert parents.setdefault((j,rows[0]),total)==total
    assert parents==parts
    if key=='third':
        assert parts=={(j,r[0]):v for j,n,r,v in parse('rows-marked')}
    by2=Counter();width=Counter()
    for (m,s,t),cnt in sets.items():
        candidates=[];seen=set()
        for orbit,v in cnt.items():
            assert not seen.intersection(orbit);seen.update(orbit)
            a,b=s[orbit[0]];assert a>0 and not a%2 and not b%2
            factor=1 if key!='rows' or (a-1,b-1) in s else 2
            d=factor*len(orbit)
            candidates.append((v+d-1)//d)
        bound=max(candidates)
        by2[m,s]+=bound;width[m]+=bound
    print('project',key,'base shapes',len(by2),'bins',len(sets),'totals',sorted(width.items()),sum(width.values()))
    assert sum(width.values())=={'rows':148619417,'rows-marked':148875037,'third':152904217}[key]
    return by2

def combine(hi):
    packed=Counter();weak=Counter();external=0
    for line in Path('low.log').read_text().splitlines()[:-1]:
        m,x,y,d,t,n=map(int,line.split()[1:])
        assert (x,y,t) in [(3,3,1),(8,12,1),(4,0,0),(0,0,0)]
        packed[m,d,t]+=n
    total=Counter()
    for j,_,rows,v in parse('rows-min'):
        (m,s,_),pos=normalize(j,rows,'low')
        low=[(x,y) for x,y in s if x and x%2 and y%2]
        assert len(pos)==1 and [p for p in low if (p[0]+1,p[1]+1) not in s]==[s[pos[0]]]
        leaf=sum(x==0 for x,y in s)
        total[m,len(low)-1,leaf]+=2*v
        if leaf:external+=v
        else:weak[m,s]+=v
    assert total==packed and external==408752 and sum(weak.values())==204880
    for k,n in sorted(weak.items()):print('overlap',k,'high bound',hi[k],'low count',n,'add',max(n-hi[k],0))
    both=sum((hi|weak).values())
    assert both==153108432
    chain=310879719
    cross=9126038;lowonly=80977621
    assert cross+lowonly==90103659
    print('before seven',cross+lowonly+chain+external+both)
    # Here only verify the numerical interface to the separately audited seven families.
    seven=0
    for word in product('12',repeat=3):
        div=Counter();required={(0,2*i+1) for i,ch in enumerate(word) if ch=='2'}
        for j,total,rows,v in parse('rows'):
            if set(rows[0])>=required:
                div[j+len(required)+(word[0]=='1')]+=v
        print(''.join(word),sorted(div.items()),sum(div.values()))
        seven+=sum(div.values())
    assert seven==376203084
    print('cells',cross,lowonly,seven+external,both,'net increment',seven-chain)
    assert cross+lowonly+seven+external+both==619823927
    print('PASS 619823927')

if __name__=='__main__':
    verify('star');verify('high')
    coarse();high('rows');high('rows-marked');combine(high('third'))

