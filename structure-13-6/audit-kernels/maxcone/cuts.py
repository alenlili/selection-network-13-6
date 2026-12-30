"""Check all labelled decorations, including those of both empty prefixes."""
from check import TREE,need,combinations,labelled,plans,sorter,Counter

cases={**TREE,33:((0,12),(1,12),(4,3),(3,2),(2,12)),
       43:((0,12),(3,1),(1,12),(5,4),(4,2),(2,12))}
def layer(g):
    s={x for x in range(8192) if x.bit_count()==6}
    for a,b in g:
        m=(1<<a)|(1<<b)
        s={x^m if x&m==1<<a else x for x in s}
    return s


def audit(code,tree):
    used={x for gate in tree for x in gate}
    extra=sorted(set(range(13))-used)
    checked=Counter()
    for r in range(len(used)+1):
        for mark in combinations(sorted(used),r):
            use=set(mark);part=labelled(tree,use)
            if part is None:continue
            tag,outputs,post=part
            aux=dict(zip(mark,extra))
            pre=tuple(aux.items())+tree
            path=[]
            for a,b in tree:
                for q in (a,b):
                    if q in aux:path.append((a,aux.pop(q)))
            need(not aux and len(path)==r,"placement")
            need(layer(pre)==layer(tree+tuple(path)),"image")
            checked[tag]+=1
            if code in TREE:
                width,close=sorter(pre)
                need(close==int(code in (31,32) and not {0,1,tree[0][1]}&use),"sorter")
    if code in TREE:need(set(checked)==set(plans(code)),"signature set")
    print(code,"assignments",sum(checked.values()),"distinct",len(checked),"full cuts OK")


for code in sorted(cases):audit(code,cases[code])


# Independent local classification of directed three-comparison sorters.
from itertools import product,permutations
from check import dag
counts=Counter()
for g in product(tuple(permutations(range(3),2)),repeat=3):
    ans=set()
    for x in range(8):
        t=x
        for a,b in g:
            p=1<<a;q=1<<b
            if t&(p|q)==p:t^=p|q
        ans.add((x.bit_count(),t))
    if len(ans)!=4:continue
    w,child,parents=dag(g)
    old=[x for x in parents[1] if x>=13]
    need(len(old)==1 and old[0] in (13,14),"second")
    side=old[0]-13
    need(set(parents[2])=={14-side,16-side},"third")
    counts[side]+=1
need(set(counts)=={0,1},"missing side")
print("3-wire ordered triples",6**3,"successful by second input polarity",dict(counts))
