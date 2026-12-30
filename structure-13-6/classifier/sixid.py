"""Pure Python lookup, encode and decode with a six-wire seed."""
from six import *
import json
from functools import lru_cache
PARAMETERS={(1,5):6,(3,8):68,(3,9):11279,(3,10):19997,(5,5):6}
HERE=Path(__file__).resolve().parents[1]
DATA=HERE/'kernels' if (HERE/'kernels').is_dir() else HERE/'run'
@lru_cache(5)
def book(k,m):
    require((k,m) in PARAMETERS,'kernel parameters')
    graph=Graph(DATA/f'six{k}-{m}.graph')
    require((graph.n,graph.k,graph.m)==(6,k,m),'graph header')
    graph.check_images()
    idx=Index(graph)
    require(idx.total==PARAMETERS[k,m],'kernel count')
    return idx

def lookup(k,m,j):
    require(all(type(x) is int for x in (k,m,j)),'numeric fields')
    db=book(k,m)
    require(0<=j<db.total,'wrong rank')
    code=db.unrank(j)
    g=decode(6,code)
    require(db.rank(code)==j and not check(6,k,g) and normalized(6,g)==g,'kernel')
    return g

def encode6(g):
    k,z,o=peel6(g)
    m=len(z)
    i=book(k,m).rank(canonical(6,z)[0])
    require(lookup(k,m,i)==z and rebuild6(k,z,o)==normalized(13,g),'lookup')
    return k,m,i,o

def decode6(doc):
    k,m,i,ops=doc
    x=rebuild6(k,lookup(k,m,i),ops)
    require(json.loads(json.dumps(encode6(x)))==doc,'noncanonical record')
    return x

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['get','encode','decode','test'])
    a=p.parse_args()
    if a.mode=='test':
        for (k,m),s in PARAMETERS.items():
            for i in [0,s//2,s-1]:lookup(k,m,i)
        for line in sys.stdin:
            g=read(line)
            z=encode6(g)
            require(decode6(json.loads(json.dumps(z)))==normalized(13,g),'end-to-end')
            print(*z[:3])
        print('PASS',sum(PARAMETERS.values()));return
    for line in sys.stdin:
        try:
            if a.mode=='encode':print(json.dumps(encode6(read(line)),separators=(',',':')))
            elif a.mode=='decode':print(show(decode6(json.loads(line))))
            else:print(show(lookup(*map(int,line.split()))))
        except (KeyError,TypeError,ValueError,IndexError) as ex:print(json.dumps({'invalid':str(ex)}))
if __name__=='__main__':main()
