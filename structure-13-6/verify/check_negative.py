"""Check named negative heads by a second search using L1 trees only. No ordered bans."""
from pathlib import Path
import sys,csv,subprocess,argparse
D=Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ids',nargs='*',help='one or more IDs from layers.tsv')
    ap.add_argument('--cross',type=int,choices=range(7),help='all negatives with this crossing count')
    ap.add_argument('--limit',type=int,default=16000000,help='maximum expansions per head')
    ap.add_argument('--timeout',type=int,default=3600,help='seconds per head')
    a=ap.parse_args()
    if bool(a.ids)==(a.cross is not None):ap.error('supply ids or --cross')
    with (D/'structure/short/handoff/layers.tsv').open(encoding='utf8') as f:
        K={r['id']:int(r['cross']) for r in csv.DictReader(f,delimiter='\t') if r['status']=='NO'}
    keys=a.ids or [k for k in K if K[k]==a.cross]
    cwd=D/'audit-13/single4'
    exe=D/'build'/('negative.exe' if sys.platform=='win32' else 'negative')
    for key in keys:
        if key not in K:ap.error('not a negative case: '+key)
        form=key.replace('-',' ')
        p=subprocess.run([exe,str(a.limit)],cwd=cwd,input=form+'\n',capture_output=True,text=True,timeout=a.timeout)
        if p.returncode or 'EMPTY '+form+' expanded ' not in p.stdout or 'VERIFIED 1 expanded ' not in p.stdout:
            raise ValueError((key,p.stdout[-800:],p.stderr))
        print(key,p.stdout.strip().splitlines()[-1],flush=True)
    print('VERIFIED HEADS',len(keys))
if __name__=='__main__':main()
