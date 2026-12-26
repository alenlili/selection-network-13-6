"""Validate both reference files. validate() also simulates arbitrary candidate networks."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
NAMES={d:f"top6_of_13_L30D{d}.json" for d in (9,10)}
SOURCE=("https://github.com/mvsoliveira/SNpy/blob/275c4b33d90dfdc3b91741664859dffbc4e4d253/"
        "selection-paper/networks/one-sided/top7_of_13_L30D{}.txt")
GATE_DIGEST={
    9:"9c6869aaa4b84b6bcf8230ef1661285b755da1180b04b4ca51f44998414c19c8",
    10:"ce64c6b7e28b4fd53747a35defde9d41668637d29c929c10335c24080bdce9aa",
}
FIELDS={"wires","k","size","direction","outputs","source","comparators"}

def unique_object(items):
    obj={}
    for key,value in items:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key]=value
    return obj

def validate(net):
    """Check semantics without assuming the gate count, provenance or target assignment."""
    if type(net) is not dict or any(type(net.get(k)) is not int for k in ("wires","k","size")):
        raise ValueError("wires, k and size must be JSON integers")
    if (net['wires'],net['k'])!=(13,6) or net.get("direction")!="min_to_first":
        raise ValueError("expected n=13, k=6, min_to_first")
    def wire(x):
        return type(x) is int and 0<=x<13
    outputs=net.get("outputs")
    if not isinstance(outputs,list) or len(outputs)!=6 or not all(map(wire,outputs)) or len(set(outputs))!=6:
        raise ValueError("invalid designated wires")
    gates=net.get("comparators")
    if not isinstance(gates,list) or not all(isinstance(p,list) and len(p)==2 and
                                             all(map(wire,p)) and p[0]!=p[1] for p in gates):
        raise ValueError("invalid comparator")
    if len(gates)!=net["size"]:
        raise ValueError("size mismatch")
    height=[0]*13
    for a,b in gates:
        height[a]=height[b]=max(height[a],height[b])+1
    checked=Counter()
    for mask in range(8192):
        x=[(mask>>i)&1 for i in range(13)]
        expected=sorted(x)[-6:]
        for a,b in gates:
            if x[a]>x[b]:
                x[a],x[b]=x[b],x[a]
        if sorted(x[j] for j in outputs)!=expected:
            raise ValueError(f"failed on mask {mask}, output {x}, expected {expected}")
        checked[sum(x)]+=1
    return dict(size=len(gates),depth=max(height),outputs=outputs,passed=sum(checked.values()),weight6=checked[6])

def verify_file(path, depth=None):
    net=json.loads(path.read_text(encoding="utf8"),object_pairs_hook=unique_object)
    if type(net) is not dict or set(net)!=FIELDS:
        raise ValueError("unexpected or missing metadata fields")
    if depth is None:
        depth=next((d for d in NAMES if net["source"]==SOURCE.format(d)),None)
    if depth not in NAMES or net["source"]!=SOURCE.format(depth):
        raise ValueError(f"incorrect network source for {path.name}")
    if path.name in NAMES.values() and path.name!=NAMES[depth]:
        raise ValueError(f"filename and source disagree: {path.name}")
    result=validate(net)
    if result!=dict(size=30,depth=depth,outputs=list(range(7,13)),passed=8192,weight6=1716):
        raise ValueError(f"reference metadata or result mismatch: {path.name}")
    sequence=bytes(i for gate in net["comparators"] for i in gate)
    if sha256(sequence).hexdigest()!=GATE_DIGEST[depth]:
        raise ValueError("gate order differs from the named source")
    return result

def verify_both():
    paths=[(HERE/name,d) for d,name in NAMES.items()]
    if {p.name for p in HERE.glob("top6*.json")}!=set(NAMES.values()) or not all(p.is_file() for p,d in paths):
        raise ValueError("expected both top6_of_13_L30D9.json and top6_of_13_L30D10.json")
    return [(p.name,verify_file(p,d)) for p,d in paths]

if __name__=="__main__":
    try:
        result=[(p.name,verify_file(p)) for p in map(Path,sys.argv[1:])] if sys.argv[1:] else verify_both()
        for name,stats in result:
            print(name,stats)
    except (ValueError,OSError) as exc:
        sys.exit(f"REJECTED upper bound: {exc}")
