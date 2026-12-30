"""Literal certificate for pure path deletion and deletion with uniform gates.

Reads a comparator list from stdin or a log. No imports from any solver.
"""
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

def require(x,msg='mismatch'):
    if not x:raise ValueError(msg)


def parse(filename):
    stream = Path(filename).read_text(encoding='utf-8-sig').splitlines() if filename else sys.stdin
    return [tuple(tuple(map(int,x.split(':'))) for x in line.split()) for line in stream if line.startswith('0:1 ') and len(line.split())==30]


def strip(g, i, e):
    # Physical names are persistent. After an extreme x is removed, its opponent
    # is the only surviving input associated to that comparator.
    name=list(range(13))
    result=[]
    for a,b in g:
        p,q=name[a],name[b]
        if p==i or q==i:
            z=q if p==i else p
            name[a],name[b]=(z,i) if e else (i,z)
        else:result.append((p,q))
    require(all(i not in pair for pair in result))
    return tuple(result)


def truth(g):
    rows=[j for j in range(8192) if j.bit_count()==6]
    full=(1<<1716)-1
    seed=[sum(1<<k for k,x in enumerate(rows)if x>>j&1)for j in range(13)]
    y=seed[:]
    pairs=[]
    for a,b in g:
        require(0<=a<13 and 0<=b<13 and a!=b)
        u,v=y[a],y[b]
        require(u&~v and v&~u)
        pairs.append((u&~v,v&~u))
        y[a],y[b]=u&v,u|v
    outputs=[i for i,x in enumerate(y)if x==full]
    require(len(outputs)==6)
    for x in range(8192):
        y=[(x>>i)&1 for i in range(13)]
        for i,j in g:
            if y[i]>y[j]:y[i],y[j]=y[j],y[i]
        require(sum(y[i]for i in outputs)==min(6,x.bit_count()))
    return outputs,seed,pairs,full


def visit(g):
    outputs,seed,pairs,full=truth(g)
    print('verified all 8192 rows, selected',outputs)
    ordered=Counter()
    steps=Counter()
    joint={}
    def follow(h,left,polar,ids,sizes):
        for e in 'LH':
            p=polar+e
            for i in left:
                x=strip(h,i,int(e=='H'))
                total=30-len(x)
                u=ids+(i,)
                w=sizes+(len(h)-len(x),)
                key=tuple(sorted(zip(u,p)))
                if key in joint:require(joint[key]==total,'order dependence')
                joint[key]=total
                ordered[p,total]+=1;steps[p,w]+=1
                if len(p)<3:follow(x,left-{i},p,u,w)
    follow(g,set(range(13)),'',(),())
    print('ordered pure path deletion')
    for w in range(1,4):
        for s in product('LH',repeat=w):
            word=''.join(s)
            hist=sorted((x,v)for (p,x),v in ordered.items()if p==word)
            print(word,hist)
    print('first L3/H3 to same 4',steps['LL',(3,4)],steps['HH',(3,4)])
    print('ordered total of 10 (sorted by polarity)',sorted((k,n) for k,n in steps.items() if len(k[0])==3 and sum(k[1])==10))
    require(sum(ordered.values())==26+624+13728 and len(joint)==26+312+2288)
    print('unordered pins and all uniform erasures')
    groups=Counter()
    best={}
    for key,raw in joint.items():
        p=full
        word=''.join(sorted((e for _,e in key),reverse=True))
        for i,e in key:p&=seed[i] if e=='H' else ~seed[i]
        require(p)
        loss=sum(not(u&p and v&p) for u,v in pairs)
        require(raw<=loss)
        groups[word,loss]+=1
        if word not in best or loss>best[word][0]:best[word]=loss,key,raw
    for word in ('L','H','LL','LH','HH','LLL','LLH','LHH','HHH'):
        print(word,sorted((t,v)for (w,t),v in groups.items()if w==word),'max eg',best[word])
    lowkey=lambda w:max(t for p,t in ordered if p==w)
    check=(lowkey('L')==lowkey('H')==3 and steps['LL',(3,4)]==steps['HH',(3,4)]==0)
    print('double short and no same 3+4',check)
    print('eligible three-path maximum',max(t for p,t in ordered if len(p)==3 and 'L' in p))
    print('eligible three-pin maximum with erasures',max(t for p,t in groups if len(p)==3 and 'L' in p))
    print('pure HHH exactly 10',ordered['HHH',10])


if __name__=='__main__':
    seq=parse(sys.argv[1]if sys.argv[1:]else None)
    require(seq,'no network')
    for g in seq:
        print(' '.join(f'{a}:{b}' for a,b in g));visit(g)

