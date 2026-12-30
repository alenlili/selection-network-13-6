"""Root a full v8 segment stream at a prescribed boundary and check the retained edges."""
from pathlib import Path
import sys
from shapes import parse
wd=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(wd.parent.parent/'classes'))
from burnside import Graph

spec={'x3':('0123456789032569',['x3a']),'x2p':('0123450325',['x2p1','x2p2']),'x2d':('012345670347',['x2d'])}

def make(name,write):
    pre,parts=spec[name]
    rows=[]
    for stem in parts:
        header,*tail=(wd/'work'/(stem+'.graph')).read_text(encoding='ascii').splitlines()
        rows.extend(tail)
    n,k,d,root=map(int,header.split())
    assert n==13 and k==6 and d==30 and root>0
    for i,(a,b) in enumerate(parse(pre)):
        assert list(map(int,rows.pop().split()))==[root-i,root-i-1,a,b]+list(range(13))
    h=len(pre)//2
    data=f"13 6 {30-h} {root-h}\n"+'\n'.join(rows)+'\n'
    p=wd/'handoff'/(name+'.graph')
    if write:p.write_text(data,encoding='ascii')
    else:assert p.read_text(encoding='ascii')==data
    g=Graph(p)
    g.check_images(prefix=parse(pre))
    print(name,'nodes',len(g.edges),'arcs',len(rows),'paths',g.paths())
if __name__=='__main__':
    for s in ('x3','x2p','x2d'):make(s,s!='x3' and '--emit' in sys.argv)
