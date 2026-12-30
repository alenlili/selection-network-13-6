"""Verify 585 distinct DAGs and a product factorization by independent mass counts."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from local_audit import check,check_net,gate,local

data=Path('../../structure/short/handoff')
codes=['0123456789ab0317254a698aac1a7c7b3b7a275a353667',
       '0123456789ab031c254a698a7a17ac7b3b7a275a353667',
       '0123456789ab031c25691a8a7a475a7b3b57057c373656']
exposed=[(0,1,4,5,6,7,8,9)]*2+[(2,4,1,7,5,6,8,9)]
def parse(s):
    check(len(s)%2==0)
    return tuple((int(i,16),int(j,16)) for i,j in zip(s[::2],s[1::2]))
anchor=parse('0123456789032569')
# Distinct raw wires 0..12. For a verified normalized source pair their private
# leaf names have no effect on the port ID of its two outputs.
ports={}
def diagram(seq,init=tuple(range(13))):
    stub=list(init);nodes=set();parents=[];last=[0]*len(init)
    for j,(a,b) in enumerate(seq):
        check(0<=a<b<len(init),'orientation')
        q=tuple(sorted([stub[a],stub[b]]))
        i=ports.setdefault(q,len(ports))
        check(i not in nodes,'gate collision');nodes.add(i)
        stub[a],stub[b]=13+2*i,14+2*i
        parents.append(last[a]|last[b]);last[a]=last[b]=1<<j
    return frozenset(nodes),stub,parents
def extensions(deps,remove=0):
    # If the indicated ideal is prescribed first, count all orders of its complement.
    check(all(not((1<<i)&remove) or y&~remove==0 for i,y in enumerate(deps)))
    @cache
    def visit(todo):
        if not todo:return 1
        s=0;x=todo
        while x:
            b=x&-x;x-=b
            if not deps[b.bit_length()-1]&todo:s+=visit(todo-b)
        return s
    n=visit(((1<<len(deps))-1)^remove)
    visit.cache_clear()
    return n

def earliest(seq):
    a=[0]*13;levels=defaultdict(list)
    for p in seq:
        x,y=p
        a[x]=a[y]=max(a[x],a[y])+1
        levels[a[x]].append(p)
    return levels
def pure(seq,e):
    best=0
    for w in range(13):
        steps=0
        for q in seq:
            if w in q:w=q[e];steps+=1
        best=max(best,steps)
    return best

def all_cross_shapes():
    # Every directed partial injection on at most six source gates. Test
    # the forbidden subgraphs directly without assuming a path/cycle list.
    forbidden=[[(0,1),(1,0)],[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,3)],
               [(0,1),(2,3),(4,5)],[(0,1),(1,2),(3,4),(4,5)]]
    def copies(E):
        return {frozenset((p[i],p[j]) for i,j in E) for p in permutations(range(6))}
    bad=set().union(*(copies(E) for E in forbidden))
    allowed=copies([(0,1),(1,2),(3,4)])
    count=Counter()
    for n in range(3,7):
        for dom in combinations(range(6),n):
            for image in permutations(range(6),n):
                if any(i==j for i,j in zip(dom,image)):continue
                G=frozenset(zip(dom,image))
                count[n]+=1
                if any(H<=G for H in bad):continue
                check(G in allowed,'unclassified shape');count['ok']+=1
    check(count['ok']==len(allowed))
    print('partial injections at 3..6 edges',dict(count),'one surviving orbit')

def independent_total():
    raw=Path('count.log').read_bytes()
    records=raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig').strip().splitlines()
    check(records[-1]=='VERIFIED counting complete; dual 1','incomplete log')
    totals=[(a.split()[1],int(a.split()[9])) for a in records if a.startswith('prefix ')]
    check([k for k,v in totals]==['01230312','012345032514','01234567032547','0123456789ab03478b',
                                 '0123456789ab0325698b','0123456789032569'])
    check(all(n==0 for k,n in totals[:-1]))
    return totals[-1][1]

def audit_all():
    classes=defaultdict(set);profile=Counter();mass=Counter()
    for row in (data/'x3.txt').read_text().splitlines():
        second,path,depth,output,line=row.split()
        seq=parse(line)
        check(len(seq)==30 and seq[:6]==parse('0123456789ab'),'canonical sources')
        layers=earliest(seq)
        check(layers[1]==list(seq[:6]) and sorted(layers[2])==list(parse(second)))
        check({q for q in layers[2] if max(q)<12 and q[0]%2!=q[1]%2}==set(anchor[5:]))
        check(int(depth)==len(layers))
        check((pure(seq,0),pure(seq,1),path)==(3,3,'33'))
        goal=sum(1<<i for i in check_net(seq))
        check(goal==int(output,16)==8064)
        D,stub,P=diagram(seq)
        check(D not in classes[second]);classes[second].add(D)
        omit=sum(1<<seq.index(p) for p in anchor)
        w=extensions(P,omit)
        mass[second]+=3*w
        profile[second,len(layers)]+=1
    check(len(classes)==3 and all(len(x)==195 for x in classes.values()))
    print('linear extensions times three',sorted(mass.items()),'total',sum(mass.values()))
    print('depth profiles',sorted(profile.items()))
    target=independent_total()
    check(sum(mass.values())==target,'incomplete catalogue')
    return classes

def rank(X):
    basis={}
    for w in X:
        z=w^X[0]
        while z:
            j=z.bit_length()
            if j not in basis:basis[j]=z;break
            z^=basis[j]
    return len(basis)
@cache
def labelled(X,t):
    # One direction on each labelled pair. No quotient by commutation.
    if t==0:return int(len(X)==1)
    if rank(X)>t:return 0
    s=0
    for i,j in combinations(range(8),2):
        pat={(x>>i&1)+2*(x>>j&1) for x in X}
        if 1 in pat and 2 in pat:s+=labelled(tuple(sorted(gate(X,(i,j)))),t-1)
    return s
def factor(classes):
    tails=[parse(line) for line in (data/'tails.txt').read_text().splitlines()]
    raw=[];w=0
    for t in tails:
        check(len(t)==7)
        D,_,P=diagram(t,tuple(range(8)))
        raw.append(D);w+=extensions(P)
    check(len(set(raw))==len(raw)==195,'duplicates in tails')
    images=set()
    for code,labels in zip(codes,exposed):
        seq=parse(code)
        check(len(seq)==23)
        second=''.join(f'{i:x}{j:x}' for i,j in sorted(earliest(seq)[2]))
        D,stubs,P=diagram(seq)
        check(D==frozenset.intersection(*classes[second]),'not the exact intersection')
        X={x for x in range(8192) if x.bit_count()==6}
        for g in seq:X=gate(X,g)
        check({i for i in range(13) if len({x>>i&1 for x in X})>1}==set(labels))
        Y=tuple(sorted(sum((x>>i&1)<<j for j,i in enumerate(labels)) for x in X))
        check(len(Y)==len(set(Y))==14 and rank(Y)==7)
        images.add(Y)
        combined={D|diagram(t,tuple(stubs[i] for i in labels))[0] for t in tails}
        check(len(combined)==195 and combined==classes[second],'wrong product')
        print('second',second,'exact common ideal',len(D),'combined',len(combined))
    check(len(images)==1)
    X=images.pop()
    total=labelled(X,7)
    check(w==total,'tail coverage')
    print('residual',X,'rank',rank(X),'labelled orders',total,'DAGs',len(raw))
if __name__=='__main__':
    all_cross_shapes()
    factor(audit_all())
    print('VERIFIED complete and disjoint product')

