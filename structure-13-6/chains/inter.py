"""Count the common circuits of the seven high patterns and the sorter family."""
from sorted3 import *
from itertools import product

def unmarked(g,u,ix,m,free):
    # m externally fixed initial ports; the others are fresh inputs.
    assert free==13-m
    out=Counter()
    for j in range(free//3+1):
        if j:
            cut=append_sorter(g,u,ix,m+3*(j-1))
            if not cut:break
            u,ix=cut
        f=free-3*j
        for a in partitions(j):
            v=0
            p=permutation(a)
            for b in partitions(f):
                r=list(range(m))+[m+3*p[t//3]+t%3 for t in range(3*j)]+[m+3*j+t for t in permutation(b)]
                s=list(g.id)
                for i,x in enumerate(r):s[ix[i]]=ix[x]
                v+=g.fixed(u,tuple(s))*multiplicity(b)
            w=Fraction(v*multiplicity(a),factorial(j)*factorial(f))
            for t,z in poly(a).items():out[t]+=z*w
    assert min(out.values())>=0 and all(v.denominator==1 for v in out.values())
    return out


def shared(g):
    total=Counter()
    for shape in product('12',repeat=3):
        u,ix=g.root,g.id
        m=4
        for j,t in enumerate(shape):
            if t=='2':
                a=step(g,u,ix,j,m)
                if not a:break
                u,ix=a;m+=1
        else:
            dist=unmarked(g,u,ix,m,13-m)
            v=sum(dist.values())
            if shape[:2]==('1','1'):
                a=step(g,u,ix,0,1)
                if a:
                    for (x,y),z in unmarked(g,*a,m,13-m).items():
                        dist[x,y]-=z
                        dist[x,y+1]+=z
                    assert min(dist.values())>=0
            print(''.join(shape),v,'overlap',v-dist[0,0],
                  ' '.join(f'{x},{y}={z}' for (x,y),z in sorted(dist.items()) if z),flush=True)
            total.update(dist)
    print('total',sum(total.values()),'overlap',sum(total.values())-total[0,0],
          'new',total[0,0],'combined',total[0,0]+669892702)
    return total

if __name__=='__main__':
    with Engine(Path(sys.argv[1]),Path(sys.argv[2])) as g:shared(g)
