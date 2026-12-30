"""Run local cross-checks for the ten-type classification, with bounded helpers."""
from pathlib import Path
from argparse import ArgumentParser
import subprocess, sys, tempfile, hashlib

ROOT=Path(__file__).resolve().parent
EXT='.exe' if sys.platform=='win32' else ''
PY=sys.executable
def run(cmd,tokens=(),data=None,timeout=1200):
    args=[str(x) for x in cmd]
    print('+',' '.join(args),flush=True)
    p=subprocess.run(args,cwd=ROOT,stdout=subprocess.PIPE,input=data,timeout=timeout)
    s=p.stdout.decode('utf8','replace')
    if p.returncode or any(t not in s for t in tokens):
        print(s[-1300:])
        raise RuntimeError(f'unverified step {args[0]} (exit {p.returncode})')
    if s.strip():print(s.strip().splitlines()[-1],flush=True)
    return s

def py(file,*options,**kwargs):
    return run([PY,'-B',file,*options],**kwargs)

def exe(program,*options,**kwargs):
    return run([ROOT/'build'/(program+EXT),*options],**kwargs)

def local():
    g=(ROOT/'classifier/witnesses.txt').read_bytes()
    py('classifier/test_catalog.py',tokens=['PASS 10 types local'])
    py('classifier/upper_bound.py',tokens=['8034793443927444955614018048 bits 93'])
    py('classifier/sixid.py','test',tokens=['PASS 31356'],data=g)
    with tempfile.TemporaryDirectory() as d:
        py('classifier/six.py','--catalogue',d,tokens=['1 5 6','5 5 6','3 8 68','3 9 11279','3 10 19997'])
        for f in (ROOT/'kernels').glob('six*.graph'):
            if (Path(d)/f.name).read_bytes()!=f.read_bytes():raise ValueError(f.name)
    py('insertion/triple/src/certificate.py',tokens=['VERIFIED BOTH EXAMPLES'])
    py('verify/upper.py')
    forms=py('classifier/catalog.py','compact',data=g)
    nets=py('classifier/catalog.py','expand',data=forms.encode('ascii'))
    if nets.splitlines()!=g.decode('ascii').splitlines():raise ValueError('form')

def proof():
    exe('avoid',12,6,27,11,3,3,100000,120,32,tokens=['EXHAUSTED'])
    for side in (0,1):
        exe('extremes',side,1,6,1500000,0,tokens=[f'VERIFIED EMPTY side {side} widths 1..6'])
    exe('dual',-1,1,2,800000,3,tokens=['VERIFIED EMPTY side -1 widths 1..2'])
    exe('reader','l1','evidence/block13_6.tree',730000,tokens=['VERIFIED'])

def numbers():
    py('classifier/test_catalog.py','--numeric',tokens=['PASS 10 types numeric'])
    py('classifier/catalog.py','family','L4',67943,'--limit',1,tokens=['"field":"L4"'])
    py('classifier/catalog.py','children','L3H3L3',1017234098740,'--limit',1,tokens=['"state":[11,5,24]'])

def counts():
    exe('cover',1400,2400000,tokens=['DONE 10 5 21 P=111125782255780742385600 '],timeout=1550)
    exe('cover',1400,3500000,'kernels',timeout=1900,tokens=[
        'DONE 10 4 20 P=785403383534080995600 ','DONE 10 5 20 P=20291734537922584800 ',
        'DONE 11 5 23 P=4343939702994316471200 '])
    for graph,tot,p in [('u10_5.graph',470602413,20291734537922584800),
                        ('u10_4.graph',19170714789,785403383534080995600),
                        ('u11_5.graph',467030490,4343939702994316471200),
                        ('quick10.bin',1309248247344,111125782255780742385600)]:
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'terms.txt'
            f.write_text(exe('classes','kernels/'+graph,tokens=['END ']),encoding='ascii')
            py('verify/kernels/average.py',f,tokens=[f'C={tot} ',f'P={p} '])
    exe('checkpack',12,'classes/run/u12_6.bin',600000,tokens=['COMPLETE C 574968'])
    py('classes/fast.py','classes/half12.graph','--exe','classes/run/counter'+EXT,
       tokens=['C=574968 ','P=1115928504589138732800 '])

def manifest():
    rows=(ROOT/'SHA256SUMS.txt').read_text(encoding='ascii').splitlines()
    for line in rows:
        h,path=line.split('  ',1)
        x=hashlib.sha256()
        with (ROOT/path).open('rb') as f:
            for block in iter(lambda:f.read(1024*1024),b''):x.update(block)
        if x.hexdigest()!=h:raise ValueError(path)
    print('verified files',len(rows))

ROUTINES={'local':local,'proof':proof,'numbers':numbers,'counts':counts,'manifest':manifest}
if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=ROUTINES,nargs='?',default='local')
    a=p.parse_args()
    ROUTINES[a.kind]()
    print('PASS',a.kind)
