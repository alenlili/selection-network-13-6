"""Inject graph paths into successful labelled suffixes by full-image replay."""
from heads import base,parse,check
from local_audit import gate
from pathlib import Path
from hashlib import sha256

def run(kind,anchor,log):
    blob=(base/(kind+'.graph')).read_bytes()
    lines=blob.splitlines()
    n,k,r,root=map(int,lines[0].split())
    check((n,k,r)==(13,6,30-len(anchor)//2))
    rows={x for x in range(8192) if x.bit_count()==6}
    for g in parse(anchor):rows=gate(rows,g)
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
    raw=Path(log).read_bytes()
    lines2=raw.decode('utf16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()
    check(lines2[-1].startswith('VERIFIED counting complete'))
    fields=lines2[-2].split()
    check(fields[:4]==['prefix',anchor,'rows',str(len(rows))] and fields[8]=='paths')
    check(ways[-1]==int(fields[9]))
    print(kind,'verified reachable vertices',len(reach),'arcs',len(lines)-1,'labelled paths',ways[-1])
    print('exact graph coverage by distinct paths and equal total from',log)
    print('sha256',sha256(blob).hexdigest())
if __name__=='__main__':
    run('x2d','012345670347','d.log')
    import sys
    run('x2p','0123450325',sys.argv[1] if len(sys.argv)>1 else 'p.log')

