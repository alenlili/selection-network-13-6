"""Seven weight-seven failures for a 30-gate 13/6 network.
Generate necessary cases up to permutations of rows, source pairs and raw wires.
The seven bits of a column say which of the seven failures have zero on that input.
"""
from itertools import combinations, permutations

def sup(indices):
    return sum(1<<j for j in indices)

def initial():
    # The first two source columns have size three and meet once.
    # The third may be the unique repeated column of size four.
    seen=set()
    for size in (3,4):
        for c in combinations(range(7),size):
            A=(7,25,sup(c))
            if any((p&A[2]).bit_count()!=1 for p in A[:2]): continue
            pattern=tuple(sorted(tuple(p>>i&1 for p in A) for i in range(7)))
            if pattern in seen: continue
            seen.add(pattern)
            yield A

def complete(A):
    room=[6-2*sum(p>>i&1 for p in A) for i in range(7)]
    positions={p:[i for i in range(7) if p>>i&1] for p in range(1,128)}
    choices={d:[p for p in positions if len(positions[p])==d and all(p&r for r in A)]
             for d in range(3,7)}
    def fill(shape,used=(),lo=0):
        if not shape:
            if not any(room):yield used
            return
        must=sup(i for i,r in enumerate(room) if r==len(shape))
        for p in choices[shape[0]]:
            if p<lo or (p&must)!=must or not all(p&q for q in used): continue
            if any(not room[j] for j in positions[p]): continue
            for j in positions[p]:room[j]-=1
            again=len(shape)>1 and shape[0]==shape[1]
            yield from fill(shape[1:],used+(p,),p if again else 0)
            for j in positions[p]:room[j]+=1
    if A[2].bit_count()==4:
        shapes=[(3,)*6+(4,)]
    else:
        shapes=[(3,)*6+(6,), (3,)*5+(4,5), (3,)*4+(4,4,4)]
    for shape in shapes: yield from fill(shape)

def candidates():
    for A in initial():
        for tail in complete(A):
            yield A,tail
            for p in sorted(set(tail)):
                if tail.count(p)>=2:
                    more=list(tail)
                    more.remove(p)
                    more.remove(p)
                    yield A+(p,),tuple(more)

def representatives():
    tables=[[sup(perm[i] for i in range(7) if p>>i&1) for p in range(128)]
            for perm in permutations(range(7))]
    seen=set()
    for A,B in candidates():
        if (tuple(sorted(A)),tuple(sorted(B))) in seen:continue
        for t in tables:
            seen.add((tuple(sorted(t[p] for p in A)),tuple(sorted(t[p] for p in B))))
        yield A,B

def cases():
    for A,B in representatives():
        columns=tuple(p for v in A for p in (v,v))+B
        rows=[sup(i for i,w in enumerate(columns) if not w>>j&1) for j in range(7)]
        if len(set(rows))!=7 or not all(x.bit_count()==7 for x in rows): raise ValueError(rows)
        yield (len(A),*rows)

if __name__=='__main__':
    for row in cases():print(*row)
