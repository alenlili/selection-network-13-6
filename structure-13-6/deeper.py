"""Recompute optional family evidence. Time limits do not certify negatives."""
from extras import cpp,py,ROOT,EXT
import tempfile,subprocess,argparse,os
from pathlib import Path
def binfile(stem):
    return str(ROOT/'build'/(stem+EXT))
def low():
    with tempfile.TemporaryDirectory() as name:
        fs=[Path(name)/(z+'.bin') for z in ('marked','unmarked','only')]
        cpp('.','lowcross','classes/run/u12_6.bin',fs[0],0,574968,4800,10000,*fs[1:],tags=['0..574968 marked=90235394 raw=126540784 multi=263470 support=556893 cross=9126038','COMPLETE'],timeout=5000)
        for p in fs:assert p.read_bytes()==(ROOT/'audit-insertion/run'/('cross-'+p.name)).read_bytes()
def chains():
    cpp('.','graph','l1','chains/low.graph',50000,0,'01','02','03',tags=['VERIFIED vertices 1927 accepted 8482'])
    cpp('.','high','l1','chains/high.graph',2100000,2,'01','12','23',tags=['VERIFIED vertices 37119 accepted 185603'],timeout=2600)
def cones():
    d='audit-kernels/maxcone'
    cpp('.','conebase','l1/u12_5.tree','classes/run/from5.graph',tags=['VERIFIED'])
    output=cpp('.','conecover','classes/run/from5.graph',40000000,1200,43,33,42,41,32,tags=['DONE 32 P='],timeout=1300)
    py(d,'cuts.py')
    py(d,'check.py','run',binfile('conecount'),timeout=2800)
    with tempfile.TemporaryDirectory() as name:
        p=Path(name)/'coverage.log'
        p.write_text(output,encoding='ascii')
        py(d,'check.py','summary',str(p),tags=['TREES C 563149350 L 6615266'])
    cpp('.','coneoverlap','classes/run/star.bin',tags=['meet3=388568 meet12=388568 intersection_before_quotient=777136'])
def trees():
    d='audit-fields/trees'
    path=ROOT/d
    py(d,'queries.py','generate')
    for key in ('star','high'):
        graph='low' if key=='star' else key
        data=(path/(key+'.in')).read_bytes()
        p=subprocess.run([binfile('treefixed'),str(ROOT/'chains'/(graph+'.graph'))],cwd=path,input=data,capture_output=True,check=True,timeout=1200)
        assert p.stdout.splitlines()==(path/(key+'.out')).read_bytes().splitlines()
    out=cpp(d,'treelow',tags=['complete 1227264'])
    assert out.splitlines()==(path/'low.log').read_text().splitlines()
    py(d,'checks.py')
    py(d,'projection.py',tags=['PASS 619823927'])
def sorter():
    cpp('.','post','l1','chains/sorted3.graph',18000000,2,'01','02','12',tags=['VERIFIED vertices 219431 accepted 1028027'],timeout=7250)
if __name__=='__main__':
    actions={'low':low,'trees':trees,'cones':cones,'chains':chains,'sorter':sorter}
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=actions)
    a=p.parse_args()
    if not __debug__:raise SystemExit('keep assertions')
    os.environ['L3_PRIMARY']='1'
    actions[a.kind]()
    print('PASS',a.kind)
