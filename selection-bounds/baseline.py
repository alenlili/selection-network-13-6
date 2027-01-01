"""Match local tables against the SNpy tree at 766ee09b7db39078ef8397dd09eb18767256358c."""
from pathlib import Path
from hashlib import sha1
import re

BASE = Path(__file__).resolve().parent/'data/baseline'
TABLES = {
    'top10_of_16_L40D12.txt': '56ad9224290598b1e5fe58a04f7d2d326060d400',
    'top10_of_16_L41D12.txt': 'c73971dbc706fd337308c53bd114740c49d6845f',
    'top8_of_15_L37D14.txt': '0c5cebf3845a3275889217e0db9d43e67c7994a5',
    'top8_of_15_L38D12.txt': '128ae3e785daa92d3a6190fe7db4e1170a84f9a8',
    'top8_of_16_L42D14.txt': '3f7285aab745e52ec7c4bb8d0551391a305adc35',
    'top8_of_16_L42D15.txt': '6c338bc5179287e9dd64250f6834e187d5a247e7',
    'top8_of_16_L42D18.txt': 'e49d5b0ff1d8f588b690f16ccde21539e75d3947',
    'top9_of_15_L37D11.txt': 'e9f28253acbd7b45501a669b916e8e21f65db5b0',
    'top9_of_15_L37D12.txt': 'ce6f71dc1f903d500bce647f228a8fe5d0731513',
    'top9_of_16_L41D13.txt': '41f41c8f55da1b7cb06fab663c9c001e2125fc9f',
    'top9_of_16_L41D16.txt': '7c62c9dedf775a7bd96a2974ba2ccfb34ece08a6',
}

def verify():
    results = {}
    for name, digest in TABLES.items():
        raw = (BASE/name).read_bytes()
        for blob in (raw, raw.replace(b'\r\n', b'\n')):
            if sha1(b'blob %d\0' % len(blob) + blob).hexdigest() == digest:
                break
        else:
            raise ValueError(name)
        k,n,m,d = map(int, re.findall(r'\d+',name))
        f = (1<<(1<<n))-1
        x = [(f//(1+(1<<(1<<i))))<<(1<<i) for i in range(n)]
        level = [0]*n
        seq = [tuple(map(int,g.split(b':'))) for g in blob.split()]
        for i,j in seq:
            if i==j or min(i,j)<0 or max(i,j)>=n: raise ValueError(name)
            level[i]=level[j]=max(level[i],level[j])+1
            x[i],x[j]=x[i]&x[j],x[i]|x[j]
        if len(seq)!=m or max(level)!=d: raise ValueError((name,len(seq),max(level)))
        cols = sorted(x,key=int.bit_count,reverse=True)
        if any(b&~a for a in cols[:k] for b in cols[k:]):raise ValueError((name,'selection'))
        key = n,n-k
        results[key] = min((m,d),results.get(key,(m,d)))
        print(name,digest,1<<n,'rows')
    print('best at same cost',sorted(results.items()))

if __name__=='__main__': verify()
