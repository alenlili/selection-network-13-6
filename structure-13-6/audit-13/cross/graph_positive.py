"""Certify the frozen graph by injection into all labelled suffixes and equal size."""
from family import *
from hashlib import sha256
def run():
    blob=(data/'x3.graph').read_bytes()
    lines=blob.splitlines()
    n,k,r,root=map(int,lines[0].split())
    check((n,k,r,root)==(13,6,22,142))
    rows={x for x in range(8192) if x.bit_count()==6}
    for g in anchor:rows=gate(rows,g)
    check(len(rows)==233)
    out=[{} for _ in range(root+1)]
    for row in lines[1:]:
        u,v,i,j,*p=map(int,row.split())
        check(0<=v<u<=root and 0<=i<j<n and sorted(p)==list(range(n)))
        check((i,j) not in out[u])
        out[u][i,j]=(v,p)
    reach={root:(rows,r)}
    for u in range(root,0,-1):
        X,left=reach[u]
        check(len(X)>1 and left>0 and out[u])
        for g,(v,p) in out[u].items():
            Y=frozenset(sum(1<<p[b] for b in range(n) if w>>b&1) for w in gate(X,g))
            check(reach.setdefault(v,(Y,left-1))==(Y,left-1))
    check(not out[0] and len(reach[0][0])==1 and reach[0][1]==0)
    ways=[1]
    for u in range(1,len(out)):ways.append(sum(ways[v] for v,_ in out[u].values()))
    ref=independent_total()
    check(ways[-1]==ref)
    print('verified reachable vertices',len(reach),'arcs',len(lines)-1,'labelled paths',ways[-1])
    print('exact graph coverage by distinct paths and independent upper bound')
    print('sha256',sha256(blob).hexdigest())
if __name__=='__main__':run()
