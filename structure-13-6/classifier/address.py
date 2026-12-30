"""Deterministic integer coordinates for all optimal (13,6,30) port graphs.

A coordinate is a sparse address, not a dense rank.  The envelope count is
independent of the selector test.  No C++ executable is needed.
"""
from functools import cache
from argparse import ArgumentParser
from math import comb, perm, factorial
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
if (HERE.parent/'classes').is_dir(): CLASSES=HERE.parent/'classes'
else: CLASSES=HERE.parents[1]/'classes'
sys.path.insert(0,str(CLASSES))
from circuits import canonical, decode, gate_text, read_gates, select, require

N,K,M=13,6,30


@cache
def incomplete(r,l,p,o,f,q):
    """Finish one layer. l ports remain of which 2p form complete sibling pairs.
    o older ports, f untouched inputs, q already selected gates, r budget at start.
    """
    if r==q or not l:
        return finish(r-q,q,f) if q else 0
    whole=int(p>0)
    a,b=l-1,p-whole
    z=incomplete(r,a,b,o,f,q)
    if f:z+=incomplete(r,a,b,o,f-1,q+1)
    if o:z+=o*incomplete(r,a,b,o-1,f,q+1)
    if b:z+=2*b*incomplete(r,a-1,b-1,o,f,q+1)
    singles=l-2*p-(1-whole)
    if singles:z+=singles*incomplete(r,a-1,b,o,f,q+1)
    return z


@cache
def finish(r,d,f):
    if not r:return int(f==0)
    if r<f:return 0
    return incomplete(r,2*d,d,N-2*d-f,f,0)


@cache
def check_formula(r,d,f):
    # Distinct calculation by inclusion-exclusion on sibling edges.
    if not r:return int(f==0)
    o=N-2*d-f
    z=0
    for i in range(d+1):
        for j in range(min(o,2*d-2*i)+1):
            for h in range(min(f,2*d-2*i-j)+1):
                q=i+j+h
                if not (1<=q<=r):continue
                ways=sum((-1)**a*comb(d,a)*perm(2*d-2*a,2*(i-a)+j+h)//
                         (2**(i-a)*factorial(i-a)*factorial(j)*factorial(h))
                         for a in range(i+1))*perm(o,j)
                z+=ways*check_formula(r-q,q,f-h)
    return z


SIZES=tuple(finish(M-d,d,N-2*d) for d in range(1,N//2+1))
BOUND=sum(SIZES)


def mate(x):
    return ((x-1)^1)+1


def complete_count(latest):
    return sum(mate(x) in latest for x in latest)//2


def options(r,last,old,fresh,q):
    """Choose a port in a whole pair first. One symbol denotes any fresh input."""
    x=min((x for x in last if mate(x) in last),default=min(last))
    a=last-{x}
    for y in [-1]+([0] if fresh else [])+sorted(old)+sorted(a-{mate(x)}):
        newer=a-{y}
        older=old-{y}
        free=fresh-(y==0)
        width=q+(y!=-1)
        ways=incomplete(r,len(newer),complete_count(newer),len(older),free,width)
        yield x,y,ways,newer,older,free


def locate(code=None,number=None):
    """Translate both ways on the ambient source-numbered universe."""
    forward=code is not None
    if forward:
        d=len(code[0])
        require(1<=d<=N//2 and code[0]==((0,0),)*d,'source layer')
        number=sum(SIZES[:d-1])
    else:
        require(type(number) is int and 0<=number<BOUND,'outside address space')
        for d,span in enumerate(SIZES,1):
            if number<span:break
            number-=span
    out=[((0,0),)*d]
    old,last,fresh=set(),set(range(1,2*d+1)),N-2*d
    used=d
    while used<M:
        r=M-used
        wanted={}
        if forward:
            require(len(out)<len(code),'missing layer')
            for i,j in code[len(out)]:
                if i in last:wanted[i]=j
                if j in last:wanted[j]=i
        standby=old|last
        row=[]
        while last and len(row)<r:
            for x,y,count,a,b,h in options(r,last,old,fresh,len(row)):
                if forward:
                    if wanted.get(x,-1)!=y:
                        number+=count
                        continue
                    require(count>0,'impossible layer')
                elif number>=count:
                    number-=count
                    continue
                last,old,fresh=a,b,h
                if y!=-1:
                    row.append((min(x,y),max(x,y)))
                    standby.difference_update((x,y))
                break
            else:raise ValueError('missing choice')
        require(row,'empty layer')
        row=tuple(sorted(row))
        if forward:require(row==code[len(out)],'layer mismatch')
        out.append(row)
        old,last=standby,set(range(2*used+1,2*(used+len(row))+1))
        used+=len(row)
    require(not fresh,'untouched wire')
    if forward:
        require(tuple(out)==code and 0<=number<BOUND,'address error')
        return number
    require(number==0,'incomplete address')
    return tuple(out)


def address(net):
    require(len(net)==M and all(0<=i<N and 0<=j<N and i!=j for i,j in net),'gates')
    select(N,K,net)
    return locate(code=canonical(N,net)[0])


def representative(addr):
    code=locate(number=addr)
    net=decode(N,code)
    select(N,K,net)
    require(canonical(N,net)[0]==code,'noncanonical source numbering')
    return net


def describe():
    for d,w in enumerate(SIZES,1):
        require(check_formula(M-d,d,N-2*d)==w,'independent coefficient')
        print(d,w)
    print('space',BOUND,'bits',(BOUND-1).bit_length())


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['number','get','space'])
    a=p.parse_args()
    if a.mode=='space':
        describe()
        return
    for raw in sys.stdin:
        try:
            if a.mode=='number':
                print(f'{address(read_gates(raw,N,M)):032x}',flush=True)
            else:
                key=raw.strip().lower()
                require(len(key)==32 and set(key)<=set('0123456789abcdef'),'32 hex digits')
                print(gate_text(representative(int(key,16))),flush=True)
        except ValueError as e:
            print('INVALID',e,flush=True)


if __name__=='__main__':main()