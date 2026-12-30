"""Direct proof for the two principal examples in COUNTER.md and STRONG.md.
Only the standard library and the local text of the examples are needed.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]


def ensure(x, *arg):
    if not x:
        raise ValueError(arg)


def examples(doc):
    blocks = (ROOT / 'handoff' / doc).read_text(encoding='utf8').split('~~~')
    for block in blocks[1::2]:
        if block.startswith('powershell'):
            continue
        yield tuple(tuple(int(u) for u in w.split(':')) for w in block.split())


@lru_cache(None)
def layer(n, k):
    rows = [w for w in range(1 << n) if w.bit_count() == k]
    return tuple(sum(1 << j for j,w in enumerate(rows) if w >> i & 1)
                 for i in range(n)), (1 << len(rows))-1


def selection(n,k,net):
    # Test all 2^n input words directly, without deduplicating rows.
    fixed = 0
    for x in range(1 << n):
        y = x
        for a,b in net:
            ensure(0<=a<n and 0<=b<n and a!=b)
            if (y>>a&1) and not (y>>b&1):
                y ^= (1 << a) | (1 << b)
        if x.bit_count() == k:
            if not fixed:
                fixed = y
            ensure(fixed == y)
    for x in range(1 << n):
        y = x
        for a,b in net:
            if (y>>a&1) and not (y>>b&1):
                y ^= (1 << a) | (1 << b)
        ensure((fixed&y).bit_count()==min(k,x.bit_count()))
    return [i for i in range(n) if fixed>>i&1]


def trim(n,k,net):
    # Delete *all* comparators acting uniformly on the current layer.
    col,all_rows=layer(n,k)
    table=list(col)
    labels=list(range(n))
    reduced=[]
    for a,b in net:
        i,j=labels[a],labels[b]
        x,y=table[i],table[j]
        if not (x & ~y):
            continue
        if not (y & ~x):
            labels[a],labels[b]=j,i
            continue
        reduced.append((i,j))
        table[i],table[j]=x&y,x|y
    ensure(table.count(0)==n-k and table.count(all_rows)==k,'selector',n,k)
    return tuple(reduced)


def delete(n,net,j,e):
    # Keep the hole at the e output and route its opponent through.
    ports=list(range(n-1))
    ports.insert(j,-1)
    reduced=[]
    for a,b in net:
        p,q=ports[a],ports[b]
        if p<0 or q<0:
            ports[a+e*(b-a)]=-1
            ports[b+e*(a-b)]=max(p,q)
        else:
            reduced.append((p,q))
    return tuple(reduced)


def classify(net):
    ordered=Counter()
    cleaned=Counter()
    bypin={}
    def walk(n,k,raw,compact,labels,word,pins):
        for i,name in enumerate(labels):
            for e in (0,1):
                p=word+'LH'[e]
                key=tuple(sorted(pins+((name,e),)))
                old=delete(n,raw,i,e)
                h=trim(n-1,k-e,delete(n,compact,i,e))
                ensure(len(h)==len(trim(n-1,k-e,old)),'changed by erasure order')
                outcome=(30-len(old),30-len(h))
                ensure(bypin.setdefault(key,outcome)==outcome,'changed by pin order')
                ordered[p,outcome[0]]+=1
                cleaned[p,outcome[1]]+=1
                if len(p)<3:
                    walk(n-1,k-e,old,h,labels[:i]+labels[i+1:],p,key)
    ensure(len(net)==30 and trim(13,6,net)==net)
    print('all binary rows OK, selected',selection(13,6,net))
    walk(13,6,net,net,tuple(range(13)),'',())
    ensure(len(bypin)==2626)
    ensure(sum(ordered.values())==sum(cleaned.values())==26+624+13728)
    def summary(c,w):
        return dict(sorted((z,m)for (u,z),m in c.items() if u==w))
    result={}
    for t in range(1,4):
        for pattern in product('LH',repeat=t):
            w=''.join(pattern)
            a,b=summary(ordered,w),summary(cleaned,w)
            result[w]=(max(a),max(b))
            ensure(max(a)<=3 if t==1 else max(a)<=6 if t==2 else True)
            print(w,'pure',a,'trimmed',b)
    return result


def literal_erase(net):
    for n,i in [(13,0),(12,3),(11,4)]:
        net=delete(n,net,i,0)
        stable=trim(n-1,6,net)
        ensure(len(net)==3*(n-1)-9)
        ensure(len(net)-len(stable)==int(n==11))
    ensure(net[11]==net[12]==(5,9))
    print('LLL terminal duplicate',net[11:13], 'kernel length',len(stable))
    ensure(len(stable)==20 and len(selection(10,6,stable))==6)


def main():
    counter,=examples('COUNTER.md')
    strong,small=examples('STRONG.md')
    print('COUNTER')
    a=classify(counter)
    ensure(all(x<=9 for x,y in a.values()))
    ensure(a['LLL']==(9,10) and a['HHH']==(9,13))
    ensure(all(t<=3*len(w) for w,(p,t) in a.items() if w not in ('LLL','HHH')))
    literal_erase(counter)
    print('STRONG')
    b=classify(strong)
    ensure(all(t<=3*len(w) for w,(p,t) in b.items() if w!='HHH'))
    ensure(b['HHH']==(11,12) and b['LHL']==(9,9))
    for n in (13,12,11):
        counter=delete(n,counter,0,1)
    ensure(len(small)==17 and trim(10,3,counter)==small)
    print('10/3, 17 gates, all binary rows OK, selected',selection(10,3,small))
    print('VERIFIED BOTH EXAMPLES')


if __name__=='__main__':
    main()

