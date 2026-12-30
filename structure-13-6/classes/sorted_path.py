"""Count extremal path flags inside the 3-input sorter family."""
from math import factorial
from pathlib import Path
from sys import argv
from burnside import permutation,partitions,multiplicity
from circuits import divide,require
from fast import Engine,HERE
from forks import lookup


def average(g,u,ix,front):
    h=13-len(front)
    total=0
    for p in partitions(h):
        action=front+tuple(13-h+i for i in permutation(p))
        s=list(g.id)
        for j,k in enumerate(action):s[ix[j]]=ix[k]
        total+=multiplicity(p)*g.fixed(u,tuple(s))
    return divide(total,factorial(h))


def count(file):
    with Path(file).open(encoding="ascii") as f:
        head=tuple(map(int,next(f).split()))
        if head[3]<0:return 0
    require(head[:3]==(13,6,27),"header")
    with Engine(HERE/("run/counter.exe" if __import__("sys").platform=="win32" else "run/counter"),Path(file)) as g:
        m=average(g,g.root,g.id,(0,1,2))
        other=((3,4),(3,5),(4,5))
        second=lookup(g,other)
        q=t=0
        if second:
            require(not lookup(g,other+((6,7),(6,8),(7,8))),"three sorters")
            u,ix=second
            q=average(g,u,ix,(0,1,2,3,4,5))
            t=average(g,u,ix,(3,4,5,0,1,2))
            require(t==0,"swap fixed point")
        require(q%2==0 and m>=2*q,"pair counts")
        print("graph",file,"P",g.P,"M",m,"Q",q,"T",t,"C",2*(m-q),flush=True)
        return 2*(m-q)


def report(files):
    total,h,l,b=map(count,files)
    require(total==669892702,"sorter total")
    require(b<=min(l,h) and total>=h+l-b,"intersections")
    a=563149350;al=6615266;at=10931900;alt=125570
    low=90103659;lh=9126038
    print("S H L both",total,h,l,b)
    print("S neither H only L only both",total-h-l+b,h-b,l-b,b)
    print("union four S L",a+total+low-al-at-l+alt)
    print("union four S L H cases",a+h+lh-al-at-b+alt)
    print("covered L and H",al+b-alt,"missing from four and S",lh-al-b+alt)
    print("H outside L",a-al+h-b-at+alt)
    print("neither",total-h-l+b)
    print("L outside H",low-lh)
    print("L and H",lh)
    delta=20184
    short=153108432
    print("with transformed trees","only H",a-al+h-b-at+alt+delta,
          "neither",total-h-l+b+short,
          "H",a+h+lh-al-at-b+alt+delta,
          "all",a+total+low-al-at-l+alt+delta+short)


if __name__=="__main__":
    require(len(argv)==5,"s.graph sh.graph sl.graph shl.graph")
    report(argv[1:])
