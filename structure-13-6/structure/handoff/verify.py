"""Recompute first-two-layer coverage and verify the finite tables and witnesses."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import csv
from cross13 import head, mask, mv, orbit, parse_table
from local4 import census, full_verify, read_net, require

HERE=Path(__file__).resolve().parent
GOOD=[(4,1,(4,8,9)),(4,3,(0,8,9)),(4,3,(8,9,10)),(5,3,(0,10,11))]
SHAPES=((4,1),(4,2),(4,3),(5,1),(5,2),(5,3),(6,3))

def first_two(path):
    data=path.read_bytes()
    require(sha256(data).hexdigest()=='499c9baa0b249ffb749c1a7fecd280e4dcf6c5d8eac08b7a194ff6d5c4c9ff9c','12-wire graph')
    lines=iter(data.splitlines())
    n,k,length,root=map(int,next(lines).split())
    require((n,k,length,root)==(12,6,26,2254),'base graph')
    adj=[{} for _ in range(root+1)]
    for line in lines:
        a,b,i,j,*p=map(int,line.split())
        require(b<a and i<j and (i,j) not in adj[a],'base edge')
        adj[a][i,j]=b,p

    @cache
    def finish(u,F):
        if not u:return True
        for (i,j),(v,p) in adj[u].items():
            g=1<<i|1<<j
            if F&g and finish(v,mv(F|g,p)):return True
        return False

    def add(u,lab,i,j):
        x,y=sorted((lab[i],lab[j]))
        if (x,y) not in adj[u]:return None
        v,p=adj[u][x,y]
        w=[p[q] for q in lab]
        w[i],w[j]=p[x],p[y]
        return v,w

    shapes=Counter()
    def second(m,u,lab,used,edges,start):
        if used and finish(u,mv(used,lab)):
            lo,hi=set(),set()
            for i,j in edges:
                require(j<2*m and i%2==j%2 and i//2!=j//2,'bad partner')
                (hi if i%2 else lo).add((i//2,j//2))
            require(len(lo|hi)==2 and len({k for g in lo|hi for k in g})==4,'two blocks')
            require(len(lo&hi)>=1,'one diamond')
            h=3 if len(lo&hi)==2 else (1 if len(lo)==2 else 2)
            shapes[m,h]+=1
        for i in range(start,2*m):
            for j in range(i+1,n):
                g=1<<i|1<<j
                if used&g:continue
                z=add(u,lab,i,j)
                if z:second(m,*z,used|g,edges+((i,j),),i+1)
    for m in range(1,7):
        u,lab=root,list(range(n))
        for i in range(0,2*m,2):u,lab=add(u,lab,i,i+1)
        second(m,u,lab,0,(),0)
    sizes=[shapes[k] for k in SHAPES]
    require(len(shapes)==7 and sizes==[6,6,3,30,30,15,45],'head coverage')
    print('12-wire head types',len(shapes),'labelled second matchings',sizes)

def layers_file(path):
    ans={}
    for s in path.read_text(encoding='ascii').splitlines():
        t=s.split()
        if t[0]!='layer':continue
        _,m,h,z,x,g,out=t
        key=(int(m),int(h),tuple(int(i,16) for i in z),int(x,16),int(g))
        require(key not in ans,'duplicate layer')
        ans[key]={j for j in range(31) if int(out,16)>>j&1}
    return ans

def bits_of_port(A,q):
    wires=1<<q
    count=0
    for i,j in reversed(A):
        pair=1<<i|1<<j
        if wires&pair:
            count+=1
            wires|=pair
    return wires,count

def validate_net(key,tokens,times,layers):
    m,h,S,x,g=key
    net=read_net(tokens)
    full_verify(net)
    require(net[:3]==tuple((12,i) for i in S),'low star')
    pos=[t for t,pair in enumerate(net[3:],3) if 12 in pair]
    require(len(pos)==1 and net[pos[0]][0]==12,'one further contact')
    t=pos[0];q=net[t][1]
    base=net[3:t]+net[t+1:]
    H=head(m,h)
    require(base[:len(H)]==H and t>=3+len(H),'base head')
    require((times>>(t-3))&1,'canonical mark time')
    ht=[0]*12
    for r,(i,j) in enumerate(base):
        ht[i]=ht[j]=1+max(ht[i],ht[j])
        if r<len(H):require(ht[i]==(1 if r<m else 2),'layer 1 or 2')
        else:require(ht[i]>=3,'later layer')
    require(bits_of_port(net[3:t],q)==(x,g),'cone')
    ht=[0]*13
    for i,j in net[:t+1]:ht[i]=ht[j]=1+max(ht[i],ht[j])
    require(ht[12] in layers,'contact layer')
    full=(1<<12)|(1<<q)
    size=0
    for a,b in reversed(net[:t]):
        pair=1<<a|1<<b
        if pair&full:
            full|=pair
            size+=1
    require(full==((1<<12)|x|mask(S)) and size==g+3,'original cone')

def check_tables(path,ws):
    table=parse_table(path)
    labelled=Counter()
    reps=set()
    for m,h in SHAPES:
        using={}
        for S in combinations(range(12),3):
            rep=using.setdefault(orbit(m,h,S),S)
            reps.add((m,h,rep))
            if table[m,h,rep][1]:labelled[m,h]+=1
    require(set(table)==reps and len(reps)==107,'orbit table')
    active={key for key in table if table[key][1]}
    require(active==set(GOOD) and sum(labelled.values())==84,'marked heads')
    for key,t,s in zip(GOOD,[7,8,22,9],[0x1010,0x1001,0x1000,0x1001]):
        require(table[key][1:]==((1<<27)-(1<<t),s),'slot table')
    expected={k+(x,g) for k in table for x,g in table[k][0]}
    layers=layers_file(path)
    require(set(layers)==expected and len(expected)==48,'cone table')
    found=set()
    for s in ws.read_text(encoding='ascii').splitlines():
        m,h,Z,x,g,*tokens=s.split()
        key=int(m),int(h),tuple(int(i,16) for i in Z),int(x,16),int(g)
        require(key in expected and key not in found,'witness index')
        validate_net(key,tokens,table[key[:3]][1],layers[key])
        found.add(key)
    require(found==expected,'missing witness')
    print('marked heads',len(reps),'admissible',len(active),'marked positions',sum(labelled.values()))
    print('witnesses',len(found),'verified on all 8192 binary inputs')
    support=set()
    for (m,h,S,x,g),ds in layers.items():
        b=(x&mask(S)).bit_count()
        require((b<2 and g<=9) or (b==3 and g>=16),'forbidden gap')
        support.update((1+GOOD.index((m,h,S)),g,x.bit_count(),b,d) for d in ds)
    return support

def verify_counts(path,support):
    types,contacts,heads,dims,marked=Counter(),Counter(),Counter(),Counter(),set()
    for row in list(csv.reader(path.read_text(encoding='ascii').splitlines()))[1:]:
        typ,m,d,g,r,b,f,a,j,count=map(int,row)
        require(count>0 and f==g+3 and a==r+4-b,'class data')
        types[typ]+=count
        contacts[j]+=count
        heads[m,d]+=count
        dims[f,a]+=count
        marked.add((typ,g,r,b,j))
    require(marked==support and len(marked)==171,'contact signatures')
    require([types[i] for i in range(1,5)]==[60552,743154,1008,422550],'type counts')
    require(sorted(contacts)==[4,5,6,7]+list(range(9,22)),'depth gap')
    require(sorted({f for f,a in dims})==[6,7,8,11,12]+list(range(19,30)),'gate gap')
    print('class signatures',len(marked),'classes',sum(types.values()))
    print('opening widths',sorted(heads.items()))
    print('contact layers',sorted(contacts))
    print('strict ancestors',sorted({f for f,a in dims}))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--graph',type=Path,default=HERE/'old6.graph')
    p.add_argument('--marks',type=Path,default=HERE/'marked.txt')
    p.add_argument('--witnesses',type=Path,default=HERE/'witnesses.txt')
    p.add_argument('--counts',type=Path,default=HERE/'by_class.csv')
    args=p.parse_args()
    first_two(args.graph)
    support=check_tables(args.marks,args.witnesses)
    verify_counts(args.counts,support)
    require(list(census())==(HERE/'local4.txt').read_text(encoding='ascii').splitlines(),'local table')
    print('18 local images. Live prefix DAG counts by length: 1, 1, 3, 10, 10, 1')
    print('OK given L1, the verified base graph and the K exclusion')
if __name__=='__main__':
    main()
