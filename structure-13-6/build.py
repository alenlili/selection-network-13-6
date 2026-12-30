"""Build the optional C++ helpers, one at a time. No package downloads."""
from pathlib import Path
from argparse import ArgumentParser
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
EXT='.exe' if sys.platform=='win32' else ''
ITEMS={
    'layers':(('audit-13/single4/replay.cpp','build/negative'),('audit-13/cross/xcount.cpp','build/xcount'),
              ('audit-13/cross2/count.cpp','build/double'),('audit-13/cross2/layers.cpp','build/layers')),
    'adjacent':(('audit-select14/exclude.cpp','build/exclude'),('audit-select14/outlets/outlet.cpp','build/outlet'),
                ('audit-halver/audit.cpp','build/halver')),
    'families':(('audit-insertion/src/cross.cpp','build/lowcross'),
                ('audit-kernels/maxcone/base.cpp','build/conebase'),('audit-kernels/maxcone/cover.cpp','build/conecover'),
                ('audit-kernels/maxcone/count.cpp','build/conecount'),('audit-kernels/maxcone/overlap.cpp','build/coneoverlap'),
                ('audit-fields/trees/fixed.cpp','build/treefixed'),('audit-fields/trees/low.cpp','build/treelow'),
                ('verify/high.cpp','build/high'),('verify/post.cpp','build/post'),('classes/pathcut.cpp','build/pathcut')),
    'index':(('classes/counter.cpp','classes/run/counter'),('kernels/count10.cpp','build/count10')),
    'low':(('insertion/src/low.cpp','insertion/run/lowg'),),
    'proof':(('verify/short/extremes.cpp','build/extremes'),('verify/short/dual.cpp','build/dual'),
             ('insertion/src/avoid.cpp','build/avoid'),
             ('verify/reader.cpp','build/reader'),('verify/graph.cpp','build/graph'),
             ('chains/filter.cpp','build/filter')),
    'kernels':(('verify/kernels/recover.cpp','build/recover'),('classes/recover.cpp','build/recover12'),
               ('verify/kernels/cover.cpp','build/cover'),('verify/kernels/classes.cpp','build/classes'),
               ('classes/checkpack.cpp','build/checkpack')),
}


def prepare_index():
    import hashlib
    import lzma
    import tempfile
    dest=ROOT/'kernels/quick10.bin'
    expected='020bdb492f9ec4673bd924bd380c4cbe4e5a8920d36142916a859f20546d253d'
    def verify(path):
        h=hashlib.sha256()
        with path.open('rb') as f:
            for part in iter(lambda:f.read(1048576),b''):
                h.update(part)
        if path.stat().st_size!=105825105 or h.hexdigest()!=expected:
            raise ValueError('unexpected kernel data in '+str(path))
    if dest.exists():
        verify(dest)
        return
    print('unpack and verify',dest.name,flush=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        p=Path(tmp)/dest.name
        with lzma.open(str(dest)+'.xz','rb') as src,p.open('xb') as out:
            for part in iter(lambda:src.read(1048576),b''):
                out.write(part)
        verify(p)
        p.rename(dest)

def build(names,compiler=None,native=False):
    if 'index' in names or 'kernels' in names:
        prepare_index()
    flags=['-O3','-std=c++14']+(['-march=native'] if native else [])
    for key in names:
        for src,dst in ITEMS[key]:
            target=ROOT/(dst+EXT)
            target.parent.mkdir(exist_ok=True,parents=True)
            print('build',src,'->',dst+EXT,flush=True)
            subprocess.run([compiler or os.environ.get('CXX','g++'),*flags,src,'-o',str(target)],cwd=ROOT,check=True)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('group',choices=['all',*ITEMS],default='index',nargs='?')
    p.add_argument('--cxx')
    p.add_argument('--native',action='store_true',help='optimize for this CPU')
    a=p.parse_args()
    build(ITEMS if a.group=='all' else [a.group],a.cxx,a.native)
