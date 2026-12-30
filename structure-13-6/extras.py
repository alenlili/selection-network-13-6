"""Check the layer catalog and adjacent results. No writes to the evidence files."""
from pathlib import Path
import csv,sys,subprocess,argparse
from collections import Counter
ROOT=Path(__file__).resolve().parent
EXT='.exe' if sys.platform=='win32' else ''
S='structure/short'
X='audit-13/cross'
Y='audit-13/cross2'
H='halver/handoff'
def cmd(d,args,tags=(),timeout=1200):
    print(d,*args,flush=True)
    p=subprocess.run(args,cwd=ROOT/d,capture_output=True,timeout=timeout)
    s=p.stdout.decode('utf8','replace')
    if p.returncode or any(marker not in s for marker in tags):
        print(s[-1200:],p.stderr.decode('utf8','replace')[-1200:])
        raise ValueError(args)
    print(*s.splitlines()[-1:],flush=True)
    return s
def py(d,*args,**kwargs):
    return cmd(d,[sys.executable,'-B',*args],**kwargs)
def cpp(d,name,*args,**kwargs):
    return cmd(d,[str(ROOT/'build'/(name+EXT)),*map(str,args)],**kwargs)
def layers():
    py(S,'src/interface.py')
    py(S,'src/shapecheck.py',tags=['feasible 72'])
    py(S,'src/checkall.py','layers.tsv')
    py(S,'src/widths.py','layers.tsv',tags=['triples 48'])
    with (ROOT/S/'handoff/layers.tsv').open(encoding='ascii') as f:
        cases=Counter((min(2,int(row['cross'])),row['status']) for row in csv.DictReader(f,delimiter='\t'))
        assert cases=={(0,'YES'):457,(1,'YES'):346,(2,'YES'):72,(0,'NO'):98,(1,'NO'):319,(2,'NO'):907}
    py('.','verify/check_sources.py',tags=['PASS sources'])
    py(S,'src/reduce.py')
    py(S,'src/factor.py')
    py(X,'family.py',tags=['VERIFIED complete and disjoint product'])
    for d in (X,Y):py(d,'graph_positive.py')
    py(Y,'heads.py')
    py(Y,'compare.py',tags=['VERIFIED every shape'])
    print('2199 heads, 875 feasible, 1324 excluded, no open cases')
def cross():
    for d,exe,a,f in [(X,'xcount',1,'count.log'),(Y,'double',1,'d.log'),(Y,'double',0,'p.log')]:
        s=cpp(d,exe,a,tags=['VERIFIED counting complete'],timeout=2600)
        old=(ROOT/d/f).read_bytes()
        expected=old.decode('utf16' if old[:2]==b'\xff\xfe' else 'utf-8-sig').splitlines()
        for line in expected:
            if line.startswith('prefix '):
                assert ' '.join(line.split()[:10]) in s
    s=cpp(Y,'layers',tags=['done x2p','done x2d','done x3'])
    def rows(data):return sorted(line.split() for line in data.splitlines() if not line.startswith('done '))
    assert rows(s)==rows((ROOT/Y/'layers.log').read_text('ascii'))
    layers()
def adjacent():
    py(H,'prefix3.py',tags=['verified examples 14 3'])
    py(H,'marked.py','top7_of_14_L33D9.txt')
    py('audit-select14','outlets/upper.py',tags=['all 16384 OK 35'])
    py('select14','src/audit_components.py',tags=['disjoint sets verified'])
def exclusion():
    d='audit-select14'
    cpp(d,'exclude',1,1000000,600,'trees',tags=['EXHAUSTED'])
    masks=(ROOT/d/'outlets/masks.txt').read_text().splitlines()
    assert len(masks)==8
    for row in masks:
        label,x,y=row.split()
        cpp(d,'outlet',x,y,1250000,600,tags=['EXHAUSTED'])
    for i in range(1,8):
        cpp('audit-halver','halver',i,1800000 if i==1 else 8000000,1600,tags=['EXHAUSTED'],timeout=1800)
if __name__=='__main__':
    actions={'layers':layers,'cross':cross,'adjacent':adjacent,'exclusion':exclusion}
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=actions)
    a=p.parse_args()
    if not __debug__:raise SystemExit('Keep assertions enabled')
    actions[a.kind]()
    print('PASS',a.kind)
