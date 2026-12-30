"""No dependency on the structure producer. Python 3.10+."""
from pathlib import Path
from itertools import permutations, product
from collections import deque,Counter
from hashlib import sha256

H=Path('../structure/handoff')
def check(ok,*msg):
    if not ok:raise ValueError(msg)
def move(w,i,j):
    return w^(1<<i|1<<j) if (w>>i&1) and not(w>>j&1) else w
def permute(w,p):
    return sum(((w>>i)&1)<<v for i,v in enumerate(p))
def gate(X,p):
    return frozenset(move(w,*p) for w in X)
def local(word):
    X=frozenset(range(16))
    for p in word:X=gate(X,p)
    return X
def seq(s):
    if s=='-':return ()
    return tuple((int(i),int(j)) for i,j in zip(s[::2],s[1::2]))
def encode(X):
    return ''.join(format(x,'x') for x in sorted(X))
def check_net(ops):
    # Each integer column encodes its value on every one of the 8192 inputs.
    check(len(ops)==30)
    cols=list(basis)
    for i,j in ops:
        check(i!=j and min(i,j)>=0 and max(i,j)<13)
        cols[i],cols[j]=cols[i]&cols[j],cols[i]|cols[j]
    winners={i for i,C in enumerate(cols) if C&layer==layer}
    check(len(winners)==6,'goal set')
    for i in winners:
        for j in set(range(13))-winners: check(not cols[j]&~cols[i],'losing output above winner')
    return tuple(sorted(winners))
basis=[int(''.join(str((w>>i)&1) for w in reversed(range(8192))),2) for i in range(13)]
layer=int(''.join(str(int(w.bit_count()==6)) for w in reversed(range(8192))),2)
def table(s):
    return [tuple(map(int,w.split(':'))) for w in s]
def dag(seq):
    # Permute ALL gate indices, including non-topological orders. Raw inputs
    # are anonymous and used at most once. Unused output ports are implicit.
    free=[-1]*4;edges=[]
    for k,(a,b) in enumerate(seq):
        edges.append((free[a],free[b]))
        free[a],free[b]=2*k,2*k+1
    def code(p):
        labels=[-1]+[2*i+c for i in p for c in range(2)]
        out=[None]*len(seq)
        for n,(a,b) in enumerate(edges):
            out[p[n]]=tuple(sorted([labels[a+1],labels[b+1]]))
        return tuple(out)
    return min(code(p) for p in permutations(range(len(seq))))
def run():
    pairs=list(permutations(range(4),2))
    start=frozenset(range(16))
    dist={start:0};todo=deque([start]);edges={}
    while todo:
        x=todo.popleft();edges[x]=[]
        for g in pairs:
            y=gate(x,g);edges[x].append(y)
            if y not in dist:dist[y]=dist[x]+1;todo.append(y)
    # The full labelled state set is closed. Only now form orbits.
    canon={}
    for x in dist:
        if x in canon:continue
        same={frozenset(permute(w,p) for w in x) for p in permutations(range(4))}
        check(same<=dist.keys())
        c=min(map(encode,same))
        for y in same:canon[y]=c
    F={c:min(dist[x] for x in dist if canon[x]==c) for c in set(canon.values())}
    check(len(F)==18)
    print('labelled states',len(dist),'directed transitions',len(dist)*12,'orbits',len(F))
    # L1 and the two verified fixed-prefix obstructions.
    star=Path('../chains/low.graph').read_bytes()
    check(sha256(star).hexdigest()=='f5d06c9995eeb6e5bf551daaf50bca80ad336b8806fe3ea845c6d08bfe56ad0b')
    check(not any(s.startswith(b'1926 ') and s.split()[2:4]==[b'1',b'2'] for s in star.splitlines()))
    D=local(seq('01230213'));K=local(seq('01230312'))
    check(encode(D)=='08acef' and encode(K)=='048cdef')
    for p in permutations(range(4)):
        t=frozenset(permute(w,p) for w in D)
        check(not(t<=K or K<=t))
    lower={c:30-f for c,f in F.items()}
    lower[canon[K]]=27;lower[canon[local(seq('01020312'))]]=27
    upper={c:100 for c in F}
    for row in (H/'upper4.txt').read_text().splitlines():
        d,*tail=row.split();ops=table(tail);d=int(d)
        print('upper',d,'top',check_net(ops))
        lines=sorted({v for g in ops[:d] for v in g})
        check(len(lines)<=4)
        x=local([(lines.index(a),lines.index(b)) for a,b in ops[:d]])
        upper[canon[x]]=min(upper[canon[x]],30-d)
    # Compute all-pairs distances, then sandwich each residual optimum.
    path={(i,j):0 if i==j else 100 for i in F for j in F}
    for x,N in edges.items():
        for y in N:
            if canon[x]!=canon[y]:path[canon[x],canon[y]]=1
    for z in F:
        for x in F:
            for y in F:path[x,y]=min(path[x,y],path[x,z]+path[z,y])
    R={}
    for x in F:
        lo=max(lower[y]-path[y,x] for y in F)
        hi=min(upper[y]+path[x,y] for y in F)
        check(lo==hi,x,lo,hi);R[x]=lo
    expected={};rows={}
    for line in (H/'local4.txt').read_text().splitlines():
        kind,*q=line.split()
        if kind=='image':
            f,rep,r,c=q
            check(c not in expected and canon[local(seq(rep))]==c and F[c]==int(f))
            expected[c]=int(r)
        else:rows[int(q[0])]=tuple(map(int,q[1:]))
    check(R==expected)
    print('verified all 18 residual costs',sorted(Counter((F[c],R[c]) for c in F).items()))
    # Enumerate all directed gate sequences by pruning only a dead initial segment.
    words=[((),start)];counts=[]
    for d in range(7):
        for_prefix={dag(w) for w,x in words}
        asc=sum(all(i<j for i,j in w) for w,x in words)
        result=asc,len(for_prefix),len({canon[x] for w,x in words})
        check(result==rows.get(d,(0,0,0)) and len(words)==(1<<d)*asc)
        print('length',d,'directed',len(words),'ascending/DAG/image',result)
        counts.append(len(for_prefix))
        words=[(w+(p,),y) for w,x in words for p,y in zip(pairs,edges[x]) if d+1+R[canon[y]]==30]
    check(sum(counts)==26 and min(R.values())==25)
if __name__=='__main__':run()
