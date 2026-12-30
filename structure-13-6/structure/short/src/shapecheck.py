"""Verify source component generation independently by labeled matching masses."""
from collections import Counter
from math import factorial
from functools import lru_cache
from shapes import all_shapes,parse,signature
from census import stabilizers,wd
import sys

def exact_mass(m):
    @lru_cache(None)
    def count(mask,left):
        if not mask:return 1
        x=mask&-mask
        a=x.bit_length()-1
        rest=mask^x
        n=count(rest,left)
        if left:n+=left*count(rest,left-1)
        for b in range(a+1,2*m):
            if b//2!=a//2 and rest>>b&1:
                n+=count(rest^(1<<b),left)
        return n
    return count((1<<(2*m))-1,13-2*m)-1

def X(m,S):
    return sum(1 for a,b in S if b<2*m and (a^b)&1)

def K(m,S):
    pairs=set(S)
    return any((pair[0]^1,pair[1]^1)in pairs for pair in S if pair[1]<2*m and (pair[0]^pair[1])&1)

def summary():
    covered=set()
    seen_total=Counter()
    for m in range(3,7):
        tally=0;known=set();stats=Counter()
        for text,name in all_shapes(m):
            g=parse(text)
            atoms=[i for a,b in g for i in (a,b)]
            assert 0<len(g)<=6 and len(set(atoms))==2*len(g) and max(atoms)<13
            assert all(0<=a<b and a<2*m and a//2!=b//2 for a,b in g)
            key=signature(m,g)
            assert key not in known
            known.add(key)
            blocked=K(m,g)
            assert blocked==('c00' in name.split('+'))
            x=X(m,g)
            stats['K' if blocked else str(min(2,x))]+=1
            if x>=2:covered.add((m,key))
            free=13-2*m-sum(b>=2*m for a,b in g)
            denominator=sum(1 for _ in stabilizers(m,g))*factorial(free)
            mult,remainder=divmod(factorial(m)*factorial(13-2*m),denominator)
            assert not remainder
            tally+=mult
        assert tally==exact_mass(m)
        seen_total.update(stats)
        print('m',m,'mass',tally,'classes',len(known),'K,none,one,more',*(stats[x]for x in ['K','0','1','2']))
    print('totals',seen_total)
    rows=set();bill=Counter()
    for line in (wd/'handoff/census.txt').read_text().splitlines():
        data=line.split()
        if data[0]!='shape':continue
        m=int(data[2]);s=parse(data[3]);nums=list(map(int,data[4:8]))
        key=(m,signature(m,s))
        assert key in covered and key not in rows
        rows.add(key)
        assert nums[0]>0 and nums[2:]==[0,0] and (m==6 or nums[1]==0)
        bill[m,33]+=nums[0];bill[m,34]+=nums[1]
    print('covered',len(covered),'feasible',len(rows),'rejected',len(covered)-len(rows),'width-lengths',sorted(bill.items()))
    assert len(rows)==72 and len(covered)==979

if __name__=='__main__':summary()
