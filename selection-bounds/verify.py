"""Offline supplement integrity check. Requires Python 3.10+ with assertions."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import argparse
import subprocess
import sys
import re

HERE = Path(__file__).resolve().parent
NAME = 'selection-bounds'
QUICK = ['recurrence/examples.py', 'recurrence/audit/tables.py', 'evidence.py', 'upper/check.py', 'upper/routes.py', 'marked.py', 'examples.py']
FULL = QUICK + ['recurrence/check.py', 'data/classes/audit12.py', 'recurrence/audit/review.py', 'baseline.py', 'audit/tables.py', 'audit/marks.py', 'audit/tails.py']
if not __debug__:
    raise RuntimeError('Enable assertions')

def check():
    manifest = 'SHA256SUMS.txt'
    archive = NAME + '.zip'
    entries = {manifest: (HERE/manifest).read_bytes()}
    for line in entries[manifest].decode('ascii').splitlines():
        h, name = line.split('  ', 1)
        valid = name == '.gitattributes' or re.fullmatch(r'([a-zA-Z0-9_-]+/)*[A-Za-z0-9][A-Za-z0-9_.-]*',name)
        if name in entries or name == archive or not valid:
            raise ValueError(name)
        entries[name]=(HERE/name).read_bytes()
        if sha256(entries[name]).hexdigest()!=h:
            raise ValueError('Digest mismatch: '+name)
    for name in ['README.md','README.zh-CN.md','verify.py','replay.py','SNpy-LICENSE.txt']+[
           f'bounds-{lang}.{ext}' for lang in ('zh','en') for ext in ('tex','pdf')]:
        assert name in entries, name
    print('Verified SHA-256 for', len(entries)-1,'files',flush=True)
    if (HERE/archive).is_file():
        with ZipFile(HERE/archive) as z:
            assert sorted(z.namelist()) == sorted(NAME+'/'+name for name in entries)
            for name,data in entries.items():
                assert z.read(NAME+'/'+name)==data,name
        print('ZIP agrees with this directory',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',nargs='?',choices=['manifest','quick','full'],default='quick')
    mode=ap.parse_args().mode
    check()
    if mode!='manifest':
        for program in (QUICK if mode=='quick' else FULL):
            subprocess.run([sys.executable,'-B',str(HERE/program)],check=True,cwd=HERE)
        subprocess.run([sys.executable,'-B',str(HERE/'audit/insert.py'),'--near-only'],check=True,cwd=HERE)
    print('PASS',NAME,mode)
