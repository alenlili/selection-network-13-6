"""Unmarked distribution by the two possible three-wire sorters in a prefix."""
from pathlib import Path
import sys
from fractions import Fraction
from collections import Counter
from math import factorial
from time import monotonic
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'classes'
if not BASE.is_dir():BASE=HERE.parents[1]/'classes'
sys.path.insert(0,str(BASE))
from fast import Engine
from burnside import permutation,partitions,multiplicity,pair
from circuits import require

def step(g,u,ix,x,y):
    q=g.edges[u].get(pair(ix[x],ix[y]))
    if q is None:return None
    v,a,b,p=q
    r=[p[i] for i in ix];r[x],r[y]=p[a],p[b]
    return v,tuple(r)


def append_sorter(g,u,ix,i):
    for x,y in [(i,i+1),(i,i+2),(i+1,i+2)]:
        row=step(g,u,ix,x,y)
        if row is None:return None
        u,ix=row
    return u,ix


def poly(a):
    out=Counter({(0,0):1})
    for d in a:
        t=Counter()
        for (x,y),v in out.items():
            t[x+d,y]+=v;t[x,y+d]+=v;t[x,y]-=2*v
        out=t
    return out


def counts(g):
    require((g.n,g.k,g.m)==(13,6,27),'expected 13 6 27')
    u,ix=g.root,g.id
    result=Counter()
    for j in range(1,5):
        if j>1:
            block=append_sorter(g,u,ix,3*j-3)
            if not block:break
            u,ix=block
        f=13-3*j
        for a in partitions(j):
            blocks=permutation(a)
            raw=0
            for b in partitions(f):
                perm=[3*blocks[t//3]+t%3 for t in range(3*j)]+[3*j+t for t in permutation(b)]
                sigma=list(g.id)
                for t in g.id:sigma[ix[t]]=ix[perm[t]]
                z=g.fixed(u,tuple(sigma))
                if z:print('mark',j,a,b,z,flush=True)
                raw+=z*multiplicity(b)
            weight=Fraction(raw*multiplicity(a),factorial(j)*factorial(f))
            print('term',j,a,weight,flush=True)
            for p,q in poly(a).items():result[p]+=q*weight
    require(all(v.denominator==1 for v in result.values()) and
            all(v>=0 and v==result[y,x] for (x,y),v in result.items() if x+y),'distribution')
    require(sum(result.values())==0,'total')
    print('positive',-result[0,0])
    for (x,y),v in sorted(result.items()):
        if x+y and v:print('A',x,'B',y,'count',v)
    return result

if __name__=='__main__':
    t=monotonic()
    with Engine(Path(sys.argv[1]),Path(sys.argv[2])) as g:
        print('paths',g.P,flush=True)
        counts(g)
    print('time',monotonic()-t)
