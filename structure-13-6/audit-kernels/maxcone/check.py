"""Construct maximum trees from explicit low/high wire traces."""
from itertools import combinations, permutations
from collections import defaultdict,Counter
from pathlib import Path
from math import factorial,prod
from hashlib import sha256
import sys,subprocess

HERE=Path(__file__).resolve().parent
TOOLS=HERE.parents[1]
TREE={31:((0,3),(1,3),(2,3)),32:((0,12),(1,12),(3,2),(2,12)),
      41:((0,12),(3,1),(1,12),(2,12)),42:((0,12),(3,1),(1,12),(4,2),(2,12))}
GROUP=(31,32,41,42)


def need(c,why):
    if not c:raise ValueError(why)


def labelled(tree,chosen):
    live={x:frozenset([x]) for g in tree for x in g}
    ids={x:"m" if x in chosen else "i" for x in live}
    post=[];outputs={}
    for a,b in tree:
        src=live[a]|live[b]
        if set(src)<=chosen:return None
        for v in (a,b):
            if len(live[v])==1 and v in chosen:post.append(a)
        ids[b]="("+"".join(sorted((ids.pop(a),ids.pop(b))))+")"
        outputs[src]=a;del live[a];live[b]=src
    need(len(live)==1 and len(post)==len(chosen),"tree")
    return next(iter(ids.values())),outputs,post


def symmetries(raw,outputs,aux):
    # Brute-force all leaf permutations preserving the set of vertex supports.
    out=set()
    for t in permutations(raw):
        tr=dict(zip(raw,t))
        if {tr[x] for x in aux}!=set(aux):continue
        moved={i:frozenset(tr[x] for x in a) for a,i in outputs.items()}
        if set(moved.values())!=set(outputs):continue
        p=list(range(13))
        for i,a in moved.items():p[i]=outputs[a]
        for x,j in aux.items():p[j]=aux[tr[x]]
        need(sorted(p)==list(range(13)),"group action")
        out.add(tuple(p))
    return sorted(out)


def dag(g):
    wire=list(range(13));child={};parents={}
    for j,(a,b) in enumerate(g):
        x,y=wire[a],wire[b];parents[j]=(x,y);child[x]=(j,y);child[y]=(j,x)
        wire[a],wire[b]=13+2*j,14+2*j
    return wire,child,parents


def sorter(g):
    wire,child,parents=dag(g)
    d=0;closures=[]
    for j,(x,y) in parents.items():
        if max(x,y)>=13:continue
        d+=1
        for side in [0,1]:
            follow=13+2*j+side;other=13+2*j+1-side
            if follow not in child:
                need(other in child,"disconnected source")
                continue
            nxt,partner=child[follow]
            if partner>=13:continue
            back=13+2*nxt+1-side
            if back in child or other in child:
                need(back not in child or child[back][1]!=other,"embedded sorter")
                continue
            closures.append(tuple(sorted((wire.index(other),wire.index(back)))))
    need(closures in ([],[(0,1)]),("closure",g,closures))
    return d,int(bool(closures))


def plans(code):
    tree=TREE[code];raw=sorted(set(x for gate in tree for x in gate))
    holes=[i for i in range(13) if i not in raw]
    info={}
    for r in range(len(raw)+1):
        for labels in combinations(raw,r):
            t=labelled(tree,set(labels))
            if t is None:continue
            tag,outputs,cuts=t
            if tag in info:continue
            aux=dict(zip(labels,holes))
            free=holes[r:]
            # Attach each extra input to the low release of its parent.
            post=[];used=set()
            for a,b in tree:
                for x in (a,b):
                    if x in aux and x not in used:
                        post.append((a,aux[x]));used.add(x)
            need([a for a,b in post]==cuts,"cuts")
            pre=tuple(aux.items())+tree
            d,close=sorter(pre)
            group=symmetries(raw,outputs,aux)
            info[tag]=(pre,post,free,group,d,close)
    return info


def net(g):
    return " ".join(map(str,[len(g)]+[x for gate in g for x in gate]))


def run(code,exe):
    source=TOOLS/("chains/high.graph" if code==31 else f"classes/run/cone{code}.graph")
    plans0=plans(code)
    rows=[net(TREE[code]),str(len(plans0))]
    for sig,(pre,post,free,group,d,close) in plans0.items():
        rows.extend([sig,net(pre),net(post),f"{len(free)} {len(group)} {close}"," ".join(map(str,free))])
        for p in group:rows.append(" ".join(map(str,p)))
    target=TOOLS/"build"/"maxcone"
    target.mkdir(parents=True,exist_ok=True)
    case=target/f"{code}.input"
    case.write_text("\n".join(rows)+"\n",encoding="ascii")
    log=target/f"{code}.fixed"
    with case.open("rb") as inp,log.open("wb") as out:
        subprocess.run([str(Path(exe).resolve()),str(source)],stdin=inp,stdout=out,check=True,timeout=640)
    need(log.read_text().split(" sec=")[0]==(HERE/log.name).read_text().split(" sec=")[0],"fixed values")
    print(code,source.name,sha256(source.read_bytes()).hexdigest(),log.read_text().splitlines()[-1],flush=True)


def partitions(n,t=9):
    if not n:yield ()
    for a in range(1,min(n,t)+1):
        for p in partitions(n-a,a):yield p+(a,)


def exact(a,b):
    x,y=divmod(a,b)
    need(y==0,"nonintegral average")
    return x


def average(data,f,order,first):
    parts=set(partitions(f))
    need(set(data)=={(j,p) for j in range(order) for p in parts},"cycle cover")
    out=[0]*(6 if first else 1)
    for (_,p),vals in data.items():
        weight=exact(factorial(f),prod(t**m*factorial(m) for t,m in Counter(p).items()))
        need(len(vals)==len(out) and min(vals)>=0,"counts")
        for i,x in enumerate(vals):out[i]+=x*weight
    return [exact(z,factorial(f)*order) for z in out]


def witness(g,tag):
    need(len(g)==30 and all(0<=x<13 and 0<=y<13 and x!=y for x,y in g),"witness")
    rows=list(range(8192))
    for a,b in g:
        x=1<<a;m=x|(1<<b)
        seen={r&m for i,r in enumerate(rows) if i.bit_count()==6}
        need(x in seen and m^x in seen,"ineffective")
        rows=[r^m if r&m==x else r for r in rows]
    need(all((r&rows[63]) in (r,rows[63]) for r in rows),"selection")
    wire,child,parents=dag(g)
    def trace(p):
        if p<13:return "i"
        a,b=parents[(p-13)//2]
        if p%2:
            need(max(a,b)<13,"impure m")
            return "m"
        return "("+"".join(sorted((trace(a),trace(b))))+")"
    v=set()
    for i in range(13):
        h=[];x=i
        while x in child:
            j,_=child[x];h.append(j);x=14+2*j
        if len(h)==4:v.add(h[2])
        need(len(h)<=4,"long path")
    need(len(v)==1 and trace(14+2*next(iter(v)))==tag,"witness signature")
    return sum(max(a,b)<13 for a,b in parents.values())


def audit(code,reference,inter,expected_mass,ws):
    plans0=plans(code)
    lines=(HERE/f"{code}.fixed").read_text("ascii").splitlines()
    need(lines[0].startswith("GRAPH") and lines[-1].startswith("END"),"truncated")
    need(int(lines[0].split()[-1])==expected_mass,"path mass mismatch")
    fixed=defaultdict(dict);present={};empty=set()
    for line in lines[1:-1]:
        op,tag,*v=line.split()
        if op=="EMPTY":empty.add(tag);continue
        if op=="CASE":
            present[tag]=tuple(int(x.split("=")[1]) for x in v);continue
        need(op=="F","unexpected")
        j,k,typ,*values=v
        key=int(k),tuple(map(int,typ))
        q=fixed[tag,int(j)];need(key not in q,"duplicate type")
        q[key]=list(map(int,values))
    need(set(plans0)==set(present)|empty and not empty&set(present),"shape cover")
    need(set(reference)==set(plans0) and set(inter)==set(ws)==set(present),"ref coverage")
    total=[0]*4;plain=0;allwidth=Counter()
    for tag,(pre,post,free,group,d,close) in plans0.items():
        ref=reference[tag]
        if tag in empty:
            need(ref==["empty"],"lost");continue
        f,order,h=present[tag]
        need(f==len(free) and order==len(group) and int(ref[5])==order and int(ref[7])==h,"boundary")
        c,*dist=average(fixed[tag,0],f,order,True)
        s=[c]+[average(fixed[tag,t],f,order,False)[0] if fixed[tag,t] else 0 for t in (1,2,3)]
        need(sum(dist)==c and int(ref[9])==c and not any(dist[7-d:]),"total")
        widths=([0]*d+dist+[0]*7)[1:7]
        need(list(map(int,ref[11:]))+[0]*(6-len(ref[11:]))==widths,"first")
        need(widths[ws[tag]-1]>0,"witness width")
        need(s==inter[tag],"intersection discrepancy")
        if not post:plain=c
        print(code,tag,"K",order,"H4inputs",h,"C L S LS",*s,"widths",*widths)
        allwidth.update(dict(enumerate(widths,1)))
        for j,x in enumerate(s):total[j]+=x
    print("ROW",code,"types",len(present),"/",len(plans0),"plain",plain,"C L S LS",*total,
          "widths",*[allwidth[i] for i in range(1,7)])
    return total


def summary():
    logs=TOOLS/"classes/run"
    verify={logs/"from5.graph":"27e993d45904e92ed235dda2d98d4801e4de56caca9440be301268d983adf340",
            TOOLS/"chains/high.graph":"5d46c21fc9c8b6a0b78dcc0f08fc7ef24af7d260492c4ce13fac4376e12b7f44"}
    for path,h in verify.items():need(sha256(path.read_bytes()).hexdigest()==h,"graph dependency")
    refs=defaultdict(dict);witnesses=defaultdict(dict);overlap=defaultdict(dict)
    for line in (logs/"maxcone.log").read_text().splitlines():
        z,*rest=line.split()
        if z.isdigit():refs[int(z)][rest[0]]=rest[1:]
        if z=="witness":
            code,tag,*g=rest
            witnesses[int(code)][tag]=witness([tuple(map(int,s.split(":"))) for s in g],tag)
    for line in (logs/"cone-inter.log").read_text().splitlines():
        z,tag,*rest=line.split()
        if z.isdigit():overlap[int(z)][tag]=list(map(int,rest))
    mass={31:4032796189471659300600}
    for path in sys.argv[2:]:
        for line in Path(path).read_text("ascii").splitlines():
            if line.startswith("DONE "):
                _,id0,count,*_=line.split()
                mass[int(id0)]=int(count[2:])
    need(set(mass)==set(GROUP)|{33,43} and not mass[33] and not mass[43],"coverage logs")
    rows=[audit(g,refs[g],overlap[g],mass[g],witnesses[g]) for g in GROUP]
    c,l,s,b=map(sum,zip(*rows))
    print("TREES C",c,"L",l,"S",s,"LS",b,"free of both",c-l-s+b)
    if not (TOOLS/"chains/sorted3.log").exists() or __import__("os").getenv("L3_PRIMARY"):return
    pos=[int(line.split()[1]) for line in (TOOLS/"chains/sorted3.log").read_text().splitlines()
         if line.startswith("positive ")]
    need(pos==[669892702],"sorter input")
    print("VERIFIED C",c,"L",l,"S",s,"LS",b,"free of both",c-l-s+b)
    print("UNION",c,"+",pos[0],"-",s,"=",c+pos[0]-s)


if __name__=="__main__":
    if sys.argv[1]=="run":
        for code in GROUP:run(code,sys.argv[2])
    elif sys.argv[1]=="summary":summary()
    else:raise SystemExit("run exe | summary coverage_logs...")
