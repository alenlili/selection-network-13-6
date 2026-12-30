from heads import base,key,parse,check
from collections import Counter
from pathlib import Path
from hashlib import sha256

data=(base/'census.txt').read_bytes()
print('census sha256',sha256(data).hexdigest())
rows={}
for line in data.decode().splitlines():
    w=line.split()
    if w[0]=='shape':
        K=key(int(w[2]),parse(w[3]))
        check(K not in rows)
        rows[K]=(w[1],w[3],tuple(map(int,w[4:8])))
def lines(file):
    raw=Path(file).read_bytes()
    return raw.decode('utf16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()
required={(t[0],int(t[1]),t[2],t[3]) for t in map(str.split,lines('seeds.txt')) if t[0].startswith('x')}
done=set();totals=Counter();tables={};seen=set()
for line in lines('layers.log'):
    w=line.split()
    if w[0]=='done':done.add(w[1]);continue
    kind,m,S,label=w[:4];m=int(m)
    required.remove((kind,m,S,label))
    K=key(m,parse(S));hist=tuple(map(int,w[4:]))
    check(len(hist)==4 and K not in seen)
    seen.add(K)
    if sum(hist)==0:
        check(K not in rows and label=='-');continue
    check(rows.pop(K)==(kind,label,hist),line)
    for name in [(kind,m),('all',m),(kind,0),('all',0)]:
        row=tables.setdefault(name,[0]*6)
        for i,v in enumerate((1,sum(hist),*hist)):row[i]+=v
check(not rows and not required and done=={'x2p','x2d','x3'})
print('seeds',len(seen),'all matched')
print('family width shapes total 33 34 43 44')
for k,v in sorted(tables.items()):print(*k,*v)
check(tables['all',0]==[72,7645209,7430492,214717,0,0])
check(tables['all',5][3]==0 and tables['all',6][3]==214717)
print('VERIFIED every shape and path histogram')
