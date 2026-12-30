"""From the sorter suffix graph, check the other intersections."""
from inter import *

def run(g):
    a=step(g,g.root,g.id,2,3)
    # With sorter B, the third high contact can be on a fresh leaf or a cherry.
    d=unmarked(g,*a,4,9)
    print('sorted B high 111',sum(d.values()),flush=True)
    b=step(g,g.root,g.id,3,4)
    b=step(g,*b,3,2)
    d=unmarked(g,*b,5,8)
    print('sorted B high 112',sum(d.values()),flush=True)

if __name__=='__main__':
    with Engine(Path(sys.argv[1]),Path(sys.argv[2])) as g:
        if len(sys.argv)==3:run(g)
        else:
            out=unmarked(g,g.root,g.id,3,10)
            print('one marked sort',sum(out.values()),'other sorts',sum(out.values())-out[0,0])
