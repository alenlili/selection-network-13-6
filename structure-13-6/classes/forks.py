"""Independent low-chain opponents at the first three high contacts."""
from itertools import product
from math import factorial
from argparse import ArgumentParser
import sys
from circuits import divide, gate_text, select, require, raw_layers
from burnside import Graph, CounterIE, partitions, permutation, pair, multiplicity, product_coeff
from fast import Engine, HERE
from star import HIGH_STAR

sys.path.insert(0,str(HERE.parent/"insertion/src"))
from paths import lengths

START = frozenset(v for v in range(8192) if v.bit_count()==6)
PATH = HERE.parent/"chains/high.graph"


def image(g):
    rows = START
    for a,b in g:
        j = 1<<a
        mask = j | (1<<b)
        rows = {r^mask if r&mask == j else r for r in rows}
    return rows


def build(shape):
    fresh = 4
    pre,post = [],[]
    for i,t in enumerate(shape):
        for j in range(t-1):
            pre.append((i,fresh))
            post.append((i,fresh))
            fresh+=1
        pre.append((i,3))
    pre,post=tuple(pre),tuple(post)
    lhs,rhs=image(pre),image(HIGH_STAR+post)
    require(lhs==rhs,"different full cut")
    require({(y>>3)&1 for y in lhs}=={0,1},"max no longer mixed")
    return pre,post,fresh,len(raw_layers_for_prefix(pre)),len(lhs)


def raw_layers_for_prefix(net):
    seen = set()
    first = []
    for x,y in net:
        if x not in seen and y not in seen: first.append((x,y))
        seen.update((x,y))
    return first


def step(g,u,ix,x,y):
    a,b=ix[x],ix[y]
    e=g.edges[u].get(pair(a,b))
    if e is None:return None
    v,mn,mx,p=e
    out=[p[z] for z in ix]
    if a!=mn:out[x],out[y]=out[y],out[x]
    return v,tuple(out)


def lookup(g,post):
    u,ix=g.root,g.id
    for a,b in post:
        moved=step(g,u,ix,a,b)
        if not moved:return None
        u,ix=moved
    return u,ix


def group_count(c,root,index,first):
    g=c.g; f=g.n-first
    result=[0]*(1+f//2)
    u,ix=root,index
    for j in range(1+f//2):
        if j:
            moved=step(g,u,ix,first+2*j-2,first+2*j-1)
            if not moved:break
            u,ix=moved
        size=f-2*j
        for pi in partitions(j):
            t=list(g.id)
            for k,q in enumerate(permutation(pi)):
                for side in range(2):
                    t[ix[first+2*k+side]]=ix[first+2*q+side]
            value=0
            for rho in partitions(size):
                for h,v in enumerate(permutation(rho)):
                    t[ix[first+2*j+h]]=ix[first+2*j+v]
                value+=multiplicity(rho)*c.fixed(u,tuple(t))
            value*=multiplicity(pi)*divide(factorial(f),factorial(j)*factorial(size))
            for k,coeff in enumerate(product_coeff(pi)):result[k]+=coeff*value
        if j==0:total=divide(result[0],factorial(f))
    result=[divide(v,factorial(f)) for v in result]
    require(min(result)>=0 and sum(result)==total,"source counts")
    return total,result


def get_net(g,u,ix,pre):
    gates=list(pre)
    while g.edges[u]:
        v,a,b,p=next(iter(g.edges[u].values()))
        gates.append((ix.index(a),ix.index(b)))
        ix=tuple(p[t] for t in ix);u=v
    select(13,6,gates)
    require(len(gates)==30,"length")
    return tuple(gates)


def run(c,source):
    g=c.g
    # Deepest cherry has either one untouched sibling or another cherry.
    # Move an H4 contact to that cherry's first leaf. Each resulting ordered
    # post-chain prefix must occur in the complete high graph if any extension
    # of the original minimum tree is possible.
    for i in range(3):
        for pattern in (((i,4),(i,5)), ((i,4),(5,6),(i,5))):
            require(lookup(g,pattern) is None,"large minimum tree survives")
    print("large minimum trees excluded")
    found,full=0,0
    group=[0]*7
    for shape in product((1,2,3),repeat=3):
        pre,post,fresh,d0,size=build(shape)
        cut=lookup(g,post)
        label=''.join(map(str,shape))
        if cut is None:
            print(label,"empty",size)
            continue
        u,ix=cut
        amount,dist=group_count(c,u,ix,fresh)
        net=get_net(g,u,ix,pre)
        l,h=lengths(13,net)
        require(h.count(4)==1+(shape[0]==1),"extra high root")
        if 3 in shape:require(l.count(4)>0,"missing forced low path")
        dist=[0]*d0+dist
        require(dist[len(raw_layers(13,net)[0])]>0,"width")
        print(label,"cut",u,"rows",size,"named",c.fixed(u,g.id),
              "C",amount,"first",*dist[1:],flush=True)
        if source:print(label,"witness",gate_text(net),flush=True)
        if shape==(1,1,1):require(amount==310879719,"known chain")
        for j,v in enumerate(dist):group[j]+=v
        if 3 not in shape:found+=amount
        full+=amount
    print("shapes with all t<=2",found,"full",full,"first",*group[1:])


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--python",action="store_true")
    p.add_argument("--witness",action="store_true")
    args=p.parse_args()
    if args.python:
        run(CounterIE(Graph(PATH)),args.witness)
    else:
        with Engine(HERE/("run/counter.exe" if sys.platform=="win32" else "run/counter"),PATH) as g:
            run(g,args.witness)
