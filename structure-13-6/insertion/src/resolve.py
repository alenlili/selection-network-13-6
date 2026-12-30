"""Resolve the non-free marking cases in a low-four catalogue.

Records follow the scan order of low.cpp in both modes. Keep the earliest
occurrence of each exact unmarked canonical encoding. Build an offset file.
"""
import argparse
import sys
import struct
from pathlib import Path
from collections import Counter
from itertools import groupby
from hashlib import sha256
from paths import check, lengths, require, show
from codec import Slots

HERE=Path(__file__).resolve().parents[1]
CATALOGUE=HERE.parent/'classes/run/u12_6.bin'
sys.path.insert(0,str(HERE.parent/'select14/src'))
from insert import canonical
DIGEST='e11bd43fa5ad666e95d2753b4dd9165fa97b80d3f2a97db6eb5b5af90ee1e641'

def records(raw):
    require(len(raw)%7==0)
    for j in range(0,len(raw),7):
        yield raw[j:j+7]


def index(rec):
    return int.from_bytes(rec[:3],'little')


def base(data,i):
    return tuple(divmod(z,16) for z in data[i*26:(i+1)*26])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('counts',type=Path)
    p.add_argument('ambiguous',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('drops',type=Path)
    p.add_argument('--expect',type=int,required=True)
    a=p.parse_args()
    data=CATALOGUE.read_bytes()
    require(sha256(data).hexdigest()==DIGEST,'catalogue digest')
    raw=a.ambiguous.read_bytes()
    require(len(raw)==7*a.expect and len(set(records(raw)))==a.expect,'exception count')
    counts=bytearray(a.counts.read_bytes())
    require(len(counts)==4*574968)
    start=sum(t for t, in struct.iter_unpack('<I',counts))
    freq=Counter()
    drops=bytearray()
    hist=Counter()
    earlier=-1
    keys={}
    for i,group in groupby(records(raw),key=index):
        require(i>earlier and i<574968)
        earlier=i
        g=base(data,i)
        s=Slots(12,6,g,0)
        old,=struct.unpack_from('<I',counts,4*i)
        quantity=old
        for rec in group:
            x=s.build(tuple(rec[3:]))
            require(not check(13,6,x))
            low,high=lengths(13,x)
            require(low.count(4)>1+(rec[3]<12))
            key=canonical(13,x)
            if key in freq:
                quantity-=1
                drops.extend(rec)
                hist[low.count(4),high.count(4)]+=1
            freq[key]+=1
            if i==197394 and tuple(rec[3:]) in ((8,20,27,12),(21,20,27,12)):
                keys[tuple(rec[3:])]=key
        require(0<=quantity<=old)
        struct.pack_into('<I',counts,4*i,quantity)
    require(len(keys)==2 and len(set(keys.values()))==1,'missing regression')
    total=sum(t for t, in struct.iter_unpack('<I',counts))
    require(start-total==len(drops)//7==a.expect-len(freq))
    for f,data in [(a.output,counts),(a.drops,drops)]:
        with f.open('xb') as out:out.write(data)
        print(f,len(data),sha256(data).hexdigest())
    print('marked',start,'ambiguous',a.expect,'unique among ambiguous',len(freq),'dropped',start-total)
    print('number of marking orbits',sorted(Counter(freq.values()).items()))
    print('drop histogram',sorted(hist.items()))
    print('base support',sum(bool(t) for t, in struct.iter_unpack('<I',counts)))
    print('LOW FOUR CLASSES',total)

if __name__=='__main__':
    main()
