"""Random access to the unmarked low-four subfamily without expanding all lifts."""
from array import array
from bisect import bisect_right
from pathlib import Path
from collections import Counter
from hashlib import sha256
import sys
import struct
import subprocess
import tempfile
from argparse import ArgumentParser
from paths import read, show, remove, check, require, lengths
from codec import Slots, normalized
from resolve import CATALOGUE, DIGEST, HERE, base, records, index, canonical

RUN=HERE/'run'

class LowIndex:
    def __init__(self, directory=RUN, executable=None, catalogue=CATALOGUE):
        self.catalogue=Path(catalogue).resolve()
        self.directory=Path(directory).resolve()
        self.exe=Path(executable).resolve() if executable else RUN/'lowg.exe'
        self.data=self.catalogue.read_bytes()
        require(sha256(self.data).hexdigest()==DIGEST,'catalogue digest')
        raw=(self.directory/'unique4.bin').read_bytes()
        require(len(raw)==4*574968)
        offsets=array('I',[0])
        for t, in struct.iter_unpack('<I',raw):
            offsets.append(offsets[-1]+t)
        self.prefix=offsets
        self.total=offsets[-1]
        self.omit=set(records((self.directory/'dropped.bin').read_bytes()))
        self.byid={}

    def atbase(self,i):
        require(0<=i<574968,'base index')
        if i not in self.byid:
            if len(self.byid)>=16:self.byid.clear()
            with tempfile.TemporaryDirectory(dir=self.directory) as tmp:
                f=Path(tmp)/'one.bin'
                args=[str(self.exe),str(self.catalogue),str(i),str(i+1),'5',str(f)]
                p=subprocess.run(args,stdout=subprocess.PIPE,check=True,timeout=12)
                require(p.stdout.startswith(b'COMPLETE '),'incomplete scan')
                rows=[tuple(z[3:]) for z in records(f.read_bytes()) if z not in self.omit]
            require(len(rows)==self.prefix[i+1]-self.prefix[i],'offset mismatch')
            self.byid[i]=Slots(12,6,base(self.data,i),0),rows
        return self.byid[i]

    def locate(self,j):
        require(0<=j<self.total,'class index')
        i=bisect_right(self.prefix,j)-1
        table,rows=self.atbase(i)
        marks=rows[j-self.prefix[i]]
        net=table.build(marks)
        require(len(net)==30 and not check(13,6,net))
        return i,marks,net

    def unrank(self,j):
        return self.locate(j)[2]

    def find_parent(self,g):
        raw=bytes(16*a+b for a,b in normalized(12,g))
        start=0
        while True:
            pos=self.data.find(raw,start)
            require(pos>=0,'unknown base')
            if pos%26==0:return pos//26
            start=pos+1

    def rank(self,g):
        require(len(g)==30 and not check(13,6,g))
        parents={self.find_parent(remove(13,g,0,i)[0]) for i,t in enumerate(lengths(13,g)[0]) if t==4}
        require(parents,'no four-gate low path')
        i=min(parents)
        tab,rows=self.atbase(i)
        want=canonical(13,g)
        for j,marks in enumerate(rows):
            if canonical(13,tab.build(marks))==want:
                return self.prefix[i]+j
        raise ValueError('missing lift')


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--get',type=int,nargs='+')
    p.add_argument('--rank',action='store_true')
    p.add_argument('--roundtrip',action='store_true')
    p.add_argument('--dir',type=Path,default=RUN)
    p.add_argument('--exe',type=Path)
    p.add_argument('--catalogue',type=Path,default=CATALOGUE)
    a=p.parse_args()
    idx=LowIndex(a.dir,a.exe,a.catalogue)
    if a.get:
        for j in a.get:
            i,slots,g=idx.locate(j)
            if a.roundtrip:require(idx.rank(g)==j,'roundtrip')
            print(show(g),flush=True)
    elif a.rank:
        for line in sys.stdin:print(idx.rank(read(line)),flush=True)
    else:
        print('low-four classes',idx.total,'discarded markings',len(idx.omit))

if __name__=='__main__':
    main()
