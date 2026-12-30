"""Single-process replay. By default only files in this handoff are required."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
OUT=HERE.parent/'work/replay'
CXX=os.environ.get('CXX','g++')
PY=[sys.executable,'-B']

def check_file(f,expected):
    if sha256(f.read_bytes()).hexdigest()!=expected:
        raise ValueError('unexpected SHA-256 '+f.name)

def run(args,output=None):
    print('Running',Path(str(args[0])).name, args[2] if str(args[0])==sys.executable else '',flush=True)
    if output:
        with output.open('wb') as f:
            subprocess.run(args,check=True,cwd=HERE,stdout=f,timeout=120)
    else:
        subprocess.run(args,check=True,cwd=HERE,timeout=120)

def compare(actual,expected):
    if actual.read_text(encoding='ascii').splitlines()!=expected.read_text(encoding='ascii').splitlines():
        raise ValueError('different records '+expected.name)
    print('matched',expected.name,flush=True)

def compiled(name,source_data,target):
    exe=OUT/(name+('.exe' if os.name=='nt' else ''))
    flags=['-std=c++14','-Wall','-Wextra','-O3']
    if os.name=='nt':flags.append('-static')
    run([CXX,*flags,name+'.cpp','-o',str(exe)])
    run([str(exe),str(source_data)],OUT/target)
    compare(OUT/target,HERE/target)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--cross',action='store_true',help='also use the two independent branch data files')
    args=p.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    base=HERE/'old6.graph'
    check_file(base,'499c9baa0b249ffb749c1a7fecd280e4dcf6c5d8eac08b7a194ff6d5c4c9ff9c')
    compiled('mark12',base,'marked.txt')
    if args.cross:
        stream=HERE.parents[1]/'classes/run/star.bin'
        check_file(stream,'b78c573b3a547600a6e189be06702d2a1e698f39cecfdd6eccfa330be8becde3')
        compiled('by_class',stream,'by_class.csv')
        run([*PY,'cross13.py',str(OUT/'marked.txt'),str(OUT/'witnesses.txt')])
        compare(OUT/'witnesses.txt',HERE/'witnesses.txt')
    run([*PY,'verify.py','--marks',str(OUT/'marked.txt')])
    print('REPLAY COMPLETE',flush=True)

if __name__=='__main__':
    main()
