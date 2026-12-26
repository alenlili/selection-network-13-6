"""8 wires, weight 4. No column permutations, count-based cuts, or path limits."""
from itertools import permutations

A=((0,1),(0,2),(1,2),(1,3),(1,4),(3,4),(3,5),(0,3),(2,5),(6,7))
B=((0,1),(0,2),(1,2),(3,4),(0,3),(1,4),(3,5),(2,5),(2,6),(2,7))
FINISH=((1,3),(2,4),(3,6),(3,7))
LAYER=frozenset(x for x in range(256) if x.bit_count()==4)
PAIRS=list(permutations(range(8),2))

def need(ok,message):
    if not ok:
        raise ValueError(message)

def gate(x,i,j):
    if (x>>i)&1 and not (x>>j)&1:
        return x^((1<<i)|(1<<j))
    return x

# Preserve the labels and the two directions of all 28 pairs.
ACTION={pair:tuple(gate(x,*pair) for x in range(256)) for pair in PAIRS}
def image(state,path):
    for pair in path:
        table=ACTION[pair]
        state=frozenset(table[x] for x in state)
    return state

def bfs(state):
    frontier={state}
    levels=[]
    for _ in range(4):
        frontier={frozenset(table[x] for x in prev) for prev in frontier for table in ACTION.values()}
        levels.append((len(frontier),sum(len(x)==1 for x in frontier)))
    return levels

def main():
    need(len(LAYER)==70 and len(ACTION)==56,"incorrect model")
    for name,prefix,rows,expected in (
            ("A",A,[54,60,180,184,228,240],[38,671,6475,33892]),
            ("B",B,[114,120,178,184,228,240],[40,716,6852,34739])):
        state=image(LAYER,prefix)
        counts=tuple(sorted(sum((x>>i)&1 for x in state) for i in range(8)))
        need(len(prefix)==10 and sorted(state)==rows and counts==(0,1,2,2,4,4,5,6),name+" image")
        result=bfs(state)
        need([m for m,_ in result]==expected,name+" layer widths")
        need(not any(h for _,h in result[:3]),name+" unexpected shorter suffix")
        need(bool(result[3][1])==(name=="B"),name+" wrong feasibility")
        print(name,"prefix",prefix,"rows",rows,"profile",(len(rows),counts),flush=True)
        print("depths 1..4 (labelled sets, singleton sets)",result,flush=True)
    end=image(LAYER,B+FINISH)
    need(len(end)==1,"explicit B suffix failed")
    print("B suffix",FINISH,"output",sorted(end))
    print("PASS: equal column counts but only B has a completion in four gates")
if __name__=="__main__":
    main()
