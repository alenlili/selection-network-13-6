"""Exact local replacements for single-cross candidates, using complete two-cross graphs."""
from trim import Graph,wd
from shapes import parse,check
from interface import candidates
from census import physical_edge
from x3 import tostr_ordered,simulate,layers
from functools import lru_cache
from collections import Counter
import sys

def tags(m,S):
    cross=next((i,j)if not i%2 else(j,i)for i,j in S if j<2*m and (i^j)&1)
    raw={i:j for i,j in S if j>=2*m}
    l,h=cross
    # Q: positions in one of the anchored graphs, mapped to *P cut columns*.
    if l+1 in raw and h-1 in raw:
        yield 'x2p',(h-1,raw[h-1],l,h,l+1,raw[l+1])
    for i in range(0,2*m,2):
        if i in raw and i+1 in raw:
            yield 'x2d',(l,l+1,h-1,h,i,raw[i],i+1,raw[i+1])

def cube(seq,ports):
    # Remap cut positions in that order to 0,1,...; include the full local cube.
    image=set()
    for i in range(1<<len(ports)):
        row=[0]*13
        for j,w in enumerate(ports):row[w]=i>>j&1
        for a,b in seq:row[a],row[b]=row[a]&row[b],row[a]|row[b]
        image.add(sum(row[w]<<j for j,w in enumerate(ports)))
    return image

class Solver:
    def __init__(self,kind):
        self.g=Graph(wd/'handoff'/(kind+'.graph'))
        self.best=lru_cache(None)(self._best)
        self.prefix=parse({'x2p':'0123450325','x2d':'012345670347'}[kind])
    def _best(self,u,f):
        if not u:return ()
        for (a,b),(v,i,j,p) in self.g.edges[u].items():
            if not ((f>>a|f>>b)&1):continue
            fresh=sum(1<<p[h] for h in range(13) if h in (a,b)or f>>h&1)
            sub=self.best(v,fresh)
            if sub is not None:
                inv=[p.index(h)for h in range(13)]
                return ((i,j),)+tuple((inv[x],inv[y])for x,y in sub)
        return None
    def solve(self,m,S,ports):
        P=tuple((2*i,2*i+1)for i in range(m))+S
        if len(ports)==8:
            i,j,r,a,u,b,v,c=ports
            inside=((i,j),(r,a),(u,v),tuple(sorted((i,a))),(u,b),(v,c))
        else:inside=tuple((a,b)for a,b in P if a in ports)
        rest=tuple(e for e in P if e not in inside)
        assert len(inside)==len(self.prefix) and len(inside)+len(rest)==len(P)
        order=list(ports)
        k=0 if len(ports)==8 else 2
        if order[k]>order[3]:order[k],order[3]=order[3],order[k]
        ports=tuple(order)
        assert cube(inside,ports)==cube(self.prefix,range(len(ports))),(S,ports,inside)
        initial=ports+tuple(i for i in range(13)if i not in ports)
        ix=tuple(initial.index(k)for k in range(13))
        u=self.g.root
        for a,b in rest:
            step=physical_edge(self.g,u,ix,a,b)
            if not step:return None
            u,ix=step
        hot=sum(1<<ix[w]for a,b in S for w in (a,b))
        out=self.best(u,hot)
        if out is None:return None
        net=P+tuple((ix.index(a),ix.index(b)) for a,b in out)
        assert len(net)==30 and layers(net)[1]==S and len(layers(net)[0])==m
        simulate(net)
        return tostr_ordered(net)

def main():
    result={}
    for kind in ('x2p','x2d'):
        sol=Solver(kind)
        stats=Counter()
        for key,m,s,x,desc in candidates():
            if x!=1:continue
            S=parse(s)
            for name,ports in tags(m,S):
                if name!=kind:continue
                w=sol.solve(m,S,ports)
                if key in result:assert bool(w)==bool(result[key][0])
                result[key]=(w,name)
                stats[m,bool(w)]+=1
        print(kind,stats,sol.best.cache_info())
    lines=['id\tstatus\twitness\tproof']
    for key,(w,name) in sorted(result.items()):
        lines.append('\t'.join([key,"YES"if w else "NO",w or '-','reduce-'+name]))
    print("distinct",len(result),"yes",sum(bool(w)for w,name in result.values()))
    content='\n'.join(lines)+'\n'
    f=wd.parents[1]/'evidence/one/reduce.tsv'
    if '--emit' in sys.argv:f.write_bytes(content.encode('ascii'))
    else:assert f.read_text(encoding='ascii')==content

if __name__=='__main__':main()
