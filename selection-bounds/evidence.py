"""Check the consistency of recorded totals. Does not run a search."""
from pathlib import Path
from hashlib import sha256
import lzma,json
if not __debug__:raise RuntimeError("Enable assertions")
r=Path(__file__).resolve().parent
s=json.loads((r/'evidence/searches.json').read_text())
c=json.loads((r/'evidence/counts.json').read_text())
x=lzma.decompress((r/'data/sorted3.graph.xz').read_bytes())
assert sha256(x).hexdigest()==c['graph']=='c771bc037b63649105922b9dd80cc7b37e80b1adada0772b024b2a9e6432b095'
for key,v in s.items():
    assert v['status']==('FRONTIER' if key=='front' else 'DONE' if key in ('p13','p14') else 'EXHAUSTED')
    assert sum(v['depth'])==v['states']
roots=[s[str(i)] for i in range(1,12)]
assert [v['case'] for v in roots]==list(range(1,12))
assert [v['prefix'] for v in roots]==['0102','0112']+[
    ''.join(''.join(format(4*i+t,'x') for t in (0,1,2,3,int(i>=lo),2+int(i>=lo)))
            for i in range(total)) for total in (3,2,1) for lo in range(total,-1,-1)]
assert [sum(v[k] for v in roots) for k in ['states','trials']]==[25542321,430800942]
assert len(c['seven'])==13 and sum(c['seven'].values())==3251304 and sum(c['exempt'])==245533
assert c['class_family']==2*334956491-2*10140==669892702
assert c['class_lower_bound']==799766359+c['class_family']-263470-10806330==1458589261
assert sum(c['classes146'])==4445 and sum(c['ordered_triples'])==976716304
assert s['front']['depth'][11]==61380 and c['wiring_tests']==44245944
print("Recorded counts agree. Eleven roots, 25542321 states and 430800942 trials.")
print("13/6 lower bound 1458589261. 14/6 checked classes 4445, labelled triples 976716304.")
