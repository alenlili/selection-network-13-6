"""Serial, offline research replay. Run with -B. See README for the logical dependencies."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse, json, lzma, os, re, shutil, subprocess, sys
from verify import check, HERE

ROOTS=[str(i) for i in range(1,12)]
STEPS=[*ROOTS,'cap7','cap8','cap81','sum11','labels','cover','seven','exempt',
       'classes','profiles','caps','quota','stitch','components','independent']
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("parts",nargs="+",choices=['all','quick','full','manifest','build','roots','sample',*STEPS])
ap.add_argument("--cxx",default="g++")
ap.add_argument("--seconds",type=int,default=3600)
ap.add_argument("--states",type=int,default=30000000)
ap.add_argument("--haswell",action="store_true",help="enable Haswell instructions on a compatible CPU")
ap.add_argument("--save",type=Path,help="new directory for logs, intermediate data and executables")
opt=ap.parse_args()
assert 0<opt.states<2**31 and 0<opt.seconds<2**31
todo=set(STEPS if 'all' in opt.parts else opt.parts)
if 'roots' in todo:todo.update(ROOTS)
if 'seven' in todo:todo.add('cover')
if todo & {'manifest','quick','full'}:
    if len(opt.parts)!=1:ap.error('Run a verification mode on its own')
    subprocess.run([sys.executable,'-B',HERE/'verify.py',opt.parts[0]],check=True)
    sys.exit(0)
if 'all' in opt.parts:
    subprocess.run([sys.executable,'-B',HERE/'verify.py','full'],check=True)
else:
    check()
stats=json.loads((HERE/'evidence/searches.json').read_text())
nums=json.loads((HERE/'evidence/counts.json').read_text())
programs={
    'stage':(), 'separate':(), 'cap7':('cap','-DTARGET=7','-DBOUND=0'),
    'cap8':('cap','-DTARGET=8','-DBOUND=0'), 'cap81':('cap','-DTARGET=8','-DBOUND=1'),
    'sum11':('both','-DTARGET=8'), 'labels':('audit/labels',),
    'rowfirst':('audit/rowfirst',),'seven':(),'exempt':(),'graph':('audit/graph',),
    'closed':(),'profiles':(),'p13':('proj','-DWIRES=13','-mbmi2'),
    'p14':('proj','-DWIRES=14','-mbmi2'),'lift':('lift','-mbmi2'),'erase':('erase','-mbmi2'),
    'cap156':(),'quota':(),'front':(),'stitch':()
}
def digest(f):return sha256(f.read_bytes()).hexdigest()

def replay(work):
    def exe(name):
        target=work/(name+'.exe')
        if not target.exists():
            stem,*args=programs[name] or (name,)
            src=HERE/((stem if '/' in stem else 'src/'+stem)+'.cpp')
            flags=['-std=c++14','-O3',*args]
            if opt.haswell:flags+=['-march=haswell']
            if os.name=='nt':flags+=['-static']
            print('Building',name,flush=True)
            subprocess.run([opt.cxx,*flags,str(src),'-o',str(target)],cwd=work,check=True)
        return target
    def run(name,*cmd,stdin=None,expect=None):
        print('Running',name,flush=True)
        src=open(stdin,'rb') if stdin else None
        try:
            proc=subprocess.run(list(map(str,cmd)),cwd=work,stdin=src,stdout=subprocess.PIPE)
        finally:
            if src:src.close()
        (work/(name+'.log')).write_bytes(proc.stdout)
        out=proc.stdout.decode('utf8',errors='replace')
        if proc.returncode or ('LIMIT' in out or 'WITNESS' in out) or (expect and expect not in out):
            raise RuntimeError(f'{name}: exit {proc.returncode}\n{out[-1200:]}')
        if name in stats:
            v=stats[name]
            lines=out.splitlines()
            j,=[i for i,x in enumerate(lines) if x.startswith(v['status']+' case=')]
            for key in ['case','states','trials','memo']:
                assert int(re.search(key+r'=(\d+)',lines[j])[1])==v[key],(name,key)
            for delta,key in [(1,'depth'),(2,'reject')]:
                assert list(map(int,lines[j+delta].split()))==v[key],(name,key)
            if 'prefix' in v:assert 'root '+v['prefix']+' rows ' in out
            print(lines[j],flush=True)
        else:print(out.strip()[-430:],flush=True)
        return out
    def py(name,path,*args,**kwargs):
        return run(name,sys.executable,'-B',HERE/path,*args,**kwargs)
    if 'build' in todo:
        for key in programs:exe(key)
    limits=opt.states,opt.seconds
    for k in ROOTS:
        if k in todo:run(k,exe('stage' if int(k)<7 else 'separate'),k,*limits)
    for k in ('cap7','cap8','cap81','sum11'):
        if k in todo:run(k,exe(k),11 if k=='sum11' else 1,*limits)
    if 'labels' in todo:run('labels',exe('labels'),expect='accepted ')
    if 'cover' in todo:
        rows=py('cover','cover.py')
        assert rows.splitlines()==(HERE/'evidence/cover.txt').read_text().splitlines()
        run('rowfirst',exe('rowfirst'),stdin=work/'cover.log',expect='13 matches')
    if {'seven','exempt'}&todo:
        shutil.copytree(HERE/'data/l1',work/'data/l1')
    if 'seven' in todo:
        out=run('seven',exe('seven'),'cover.log',1,13,*limits,expect='EXHAUSTED 1..13')
        assert {a:int(b) for a,b in re.findall(r'DONE (\d+) nodes (\d+)',out)}==nums['seven']
    if 'exempt' in todo:
        out=run('exempt',exe('exempt'),0,3,6,420000,3,expect='VERIFIED EMPTY side 0 widths 3..6')
        assert list(map(int,re.findall(r'closed width \d+ expanded (\d+)',out)))==nums['exempt']
    if 'classes' in todo:
        f=work/'sorted3.graph'
        f.write_bytes(lzma.decompress((HERE/'data/sorted3.graph.xz').read_bytes()))
        assert digest(f)==nums['graph']
        run('closed',exe('closed'),f,expect='PASS closed subfamily')
        run('graph',exe('graph'),stdin=f,expect='unmarked 669892702 lower bound 1458589261')
    if 'profiles' in todo:
        for n in (12,13,14):
            target=work/f'u{n}_5.txt'
            if n==12:run('extract',exe('profiles'),5,HERE/'data/l1/u12_5.tree',target,expect='profiles=135904')
            else:run(f'p{n}',exe(f'p{n}'),*limits,3*n-10,target)
            assert digest(target)==nums['profile_sha256'][str(n)]
        for k in ['lift','erase']:run(k,exe(k),'-',*limits)
    if 'caps' in todo:
        for side in (0,1):run('side'+str(side),exe('cap156'),'-',*limits,side)
    if 'quota' in todo:
        run('low',exe('quota'),'-',*limits,0,3)
        run('high',exe('quota'),'-',*limits,1,1)
    if 'stitch' in todo:
        frontier=work/'f11.txt'
        run('front',exe('front'),'-',*limits,11,frontier)
        assert digest(frontier)==nums['frontier11']
        out=run('stitch',exe('stitch'),HERE/'data/near1.txt',frontier,11,3,1,61380,opt.seconds,
                expect='EXHAUSTED cut=11 mode=3 from=1 to=61380 last=61380 touched=61380')
        assert 'match=1910 joins=44245944 ' in out
    if 'components' in todo or 'sample' in todo:
        comp=work/'components'
        shutil.copytree(HERE/'components',comp)
        shutil.copytree(HERE/'data/pool',work/'data/pool')
        for f in ('c0.txt','c1.txt','upper33.txt','upper33_seed16.txt'):
            shutil.copyfile(HERE/'data'/f,work/'data'/f)
        if 'sample' in todo and 'components' not in todo:
            py('component_sample',comp/'insertion.py',183,184,expect='DONE files 1 legal triples')
            py('neighbors',comp/'check_neighbors.py',expect='automorphisms incl paired inputs')
    if 'components' in todo:
        for k,answer in [('slots','legal triples 39356256'),('verify','distinct classes 4440'),
                         ('insertion','DONE files 4257 legal triples 935553456'),
                         ('check_neighbors','automorphisms incl paired inputs')]:
            py(k,comp/(k+'.py'),expect=answer)
    if 'independent' in todo:
        py('insert','audit/insert.py',expect='1 39356256 ')
        py('outside','audit/outside.py',expect='outside PASS 4262 1128416 total with first 183 976716304')
    print('PASS requested steps:',*opt.parts)
    if 'all' not in todo and not set(STEPS)<=todo:print('Partial run. See paper for required premises.')

if opt.save:
    d=opt.save.resolve()
    d.mkdir(parents=True,exist_ok=False)
    replay(d)
else:
    with TemporaryDirectory(prefix='selectors-') as d:replay(Path(d))
