"""Class count upper bound with terminal exclusion and wire order."""
from fields import FIELDS,NAMES,SIZES,slot_count,U,require
from math import perm, comb
from functools import cache

@cache
def bound(n,s,h):
    if h==0:return 1
    if not n or s<h:return 0
    return max(sum(comb(h,t)*comb(l,t)*bound(n-1,s-l,h-t)
                   for t in range(1+min(h,l))) for l in range(s+1))

def factor(p,e,h):
    n,k,m=p
    if e==U:return perm(slot_count(p),h)
    return bound(n,2*m+(k if not e else n-k),h)

def main():
    total=0
    for name in NAMES:
        if name=='L3H3L4':continue
        s,steps=FIELDS[name]
        size=SIZES[s];a=[]
        for p,e,h in steps:
            t=factor(p,e,h);a.append(t);size*=t
        print(name,SIZES[s],a,size)
        total+=size
    require(total==8034793443927444955614018048,'bound')
    print('total',total,'bits',total.bit_length())
if __name__=='__main__':main()
