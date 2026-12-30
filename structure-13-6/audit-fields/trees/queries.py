"""Independent query and stabilizer builder on the audited continuation graphs."""
from collections import Counter
from itertools import permutations,product
from math import factorial,prod
from pathlib import Path
from functools import lru_cache
run=Path('../../audit-insertion/run')
source=Path('../../chains')
def parse(name):
    for raw in (run/(name+'.log')).read_text().splitlines():
        left,*right=raw.split(' | ')
        j,total,*edge=left.split()
        pieces=[edge]
        if right:
            actual,*edge=right[0].split()
            pieces.append(edge)
        else:actual=total
        yield int(j),int(total),tuple(tuple(tuple(map(int,x.split(':'))) for x in row) for row in pieces),int(actual)

def types(n,largest=9):
    if not n:yield ()
    for d in range(1,min(n,largest)+1):
        for more in types(n-d,d):yield (d,)+more

def conjugacy():
    for cycle in types(9):
        s=[];a=4
        for h in cycle:s.extend([*range(a+1,a+h),a]);a+=h
        weight=factorial(9)//prod(d**b*factorial(b) for d,b in Counter(cycle).items())
        yield s,weight

def read(mode):
    with (source/(('low' if mode=='star' else mode)+'.graph')).open() as file:
        n,k,m,root=map(int,next(file).split());assert (n,k,m)==(13,6,27)
        edges=[{} for i in range(root+1)]
        for line in file:
            u,v,x,y,*p=map(int,line.split())
            edges[u][tuple(sorted((x,y)))]=v,x,y,bytes(p)
    return edges

def stabilizer(edges,high,swap,j,rows):
    labels=[1,3,5,6] if high else [5,2,4,6]
    labels+=list(range(-1,-10,-1));u=len(edges)-1
    before=6
    def play(a,b,t):
        nonlocal u
        i,h=labels.index(a),labels.index(b)
        u,x,y,p=edges[u][tuple(sorted((i,h)))]
        labels[x],labels[y]=t,t+1
        z=labels[:]
        for l,r in enumerate(p):labels[r]=z[l]
    fresh=iter(range(-1,-10,-1))
    for _ in range(j):
        play(next(fresh),next(fresh),before+1);before+=2
    leaves=[];previous=0
    for r in rows:
        assert len(r)>0
        rowleaves={}
        for a,b in r:
            assert a<b and b>previous
            if a==0:
                a=next(fresh);rowleaves[b]=a
            play(a,b,before+1);before+=2
        previous=before-2*len(r)
        leaves.append(rowleaves)
    free=tuple(fresh)
    mask=sum(1<<i for i,x in enumerate(labels) if x<=previous)
    actions=[]
    # Free leaves consumed in a layer have uniquely determined images under a stabilizer.
    for perm in permutations(range(j)):
        for flip in range(2 if swap else 1):
            image={i:i for i in range(7)}
            if flip:
                a,b=(1,5) if high else (2,6)
                image[a],image[b]=b,a
            for d,i in enumerate(perm):image[7+2*d],image[8+2*d]=7+2*i,8+2*i
            offset=6+2*j
            for r,new in zip(rows,leaves):
                target=[tuple(sorted((image[a],image[b]))) for a,b in r]
                key=tuple(sorted(target))
                assert key>=r
                if key!=r:break
                for b,old in new.items():image[old]=new[image[b]]
                for i,q in enumerate(target):
                    t=offset+2*r.index(q)
                    image[offset+2*i+1],image[offset+2*i+2]=t+1,t+2
                offset+=len(r)*2
            else:
                for unused in permutations(free):
                    image.update(zip(free,unused))
                    p=tuple(labels.index(image[x]) for x in labels)
                    actions.append((u,mask,*p))
    assert actions
    return actions

def generate(mode):
    high=mode=='high'
    graph=read(mode)
    import io
    with io.StringIO() as tape,io.StringIO() as keys:
        for swap in (0,1):
            for tail,weight in conjugacy():
                prefix=list(range(4))
                if swap:
                    i,j=(0,2) if high else (1,3)
                    prefix[i],prefix[j]=j,i
                print(len(graph)-1,0,*prefix,*tail,file=tape)
                print('root',swap,weight,file=keys)
        for name in (['rows','rows-marked','third'] if high else ['rows-min']):
            distinct=set();terms=0
            for j,total,rows,need in parse(name):
                assert (j,rows) not in distinct
                distinct.add((j,rows))
                actions=stabilizer(graph,high,name!='rows',j,rows)
                for act in actions:print(*act,file=tape)
                terms+=len(actions)
                print(name,need,len(actions),file=keys)
            print('wrote',mode,name,len(distinct),terms)

        assert tape.getvalue().splitlines()==Path(mode+'.in').read_text('ascii').splitlines()
        assert keys.getvalue().splitlines()==Path(mode+'.key').read_text('ascii').splitlines()

def verify(mode):
    values=iter(map(int,Path(mode+'.out').read_text().splitlines()))
    totals=Counter();root=[0,0]
    for row in Path(mode+'.key').read_text().splitlines():
        label,a,b=row.split();a=int(a);b=int(b)
        if label=='root':root[a]+=b*next(values)
        else:
            assert sum(next(values) for _ in range(b))==a*b,(label,a,b)
            totals[label]+=a
    assert next(values,None) is None
    assert all(x%factorial(9)==0 for x in root)
    original,fixed=[x//factorial(9) for x in root]
    marked=(original+fixed)//2
    assert 2*marked==original+fixed
    for label,v in totals.items():assert v==(original if label=='rows' else marked)
    print('PASS',mode,'original',original,'exchange',fixed,'marked',marked,totals)

if __name__=='__main__':
    import sys
    for mode in ('star','high'):
        (generate if sys.argv[1]=='generate' else verify)(mode)

