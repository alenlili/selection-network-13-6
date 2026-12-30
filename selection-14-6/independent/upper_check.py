"""Python 3.10+. Direct verification of the two upper-bound files."""
from hashlib import sha256
from pathlib import Path
import re
import sys

source = Path(__file__).resolve().parents[1]
names = {
    "upper33.txt": "a40351b20817dbfa6953eba2c9e45c48a21d195c721001667247969083174b41",
    "upper33_seed16.txt": "7e67c4f3f57cd6121bce1034f6761c182fc9e19d9ae80e01a6505ec355dcc312",
}
target = 0b111111
layer = [x for x in range(16384) if x.bit_count() == 6]

def require(condition, why):
    if not condition:
        raise ValueError(why)

def execute(word, gates, lift=False):
    # Thresholding at 14 sends these distinct keys to the original binary word.
    if lift:
        keys = [i + 14*((word >> i) & 1) for i in range(14)]
        top = sorted(keys)[-6:]
    for a,b in gates:
        if word & (1 << a) and not word & (1 << b):
            word ^= (1 << a) | (1 << b)
        if lift:
            if keys[a] > keys[b]:
                keys[a],keys[b] = keys[b],keys[a]
            require((keys[a]>=14) == bool(word & (1<<a)) and
                    (keys[b]>=14) == bool(word & (1<<b)), "threshold disagreement")
    if lift:
        require(sorted(keys[:6]) == top, "wrong six keys")
    return word

print("Python", sys.version.split()[0], "wire 0 = least significant bit")
require(len(layer)==3003, "layer size")
for name, expected in names.items():
    raw = (source / name).read_bytes()
    digest = sha256(raw).hexdigest()
    require(digest==expected, "unexpected file version")
    gates = []
    for token in raw.decode("ascii").split():
        match = re.fullmatch(r"([0-9]|1[0-3]):([0-9]|1[0-3])", token)
        require(match is not None, token)
        a,b = map(int,match.groups())
        require(a!=b, "repeated endpoint")
        gates.append((a,b))
    require(len(gates)==33, "gate count")
    print(name, digest)
    print("33 directed gates in file order, min to first, max to second, output 0..5")
    n6 = 0
    for x in range(1<<14):
        y = execute(x, gates, lift=True)
        require(y.bit_count()==x.bit_count(), ("weight",x,y))
        require((y & target).bit_count()==min(x.bit_count(),6), ("selection",x,y))
        if x.bit_count()==6:
            require(y==target, ("layer",x,y))
            n6+=1
    require(n6==3003, "coverage")
    print("PASS 16384/16384 binary and distinct lifts, 3003/3003 weight-six -> 63")
    def bad(gs):
        return next((x for x in layer if execute(x,gs)!=target),None)
    reverse=bad(gates[::-1])
    swap=bad([(b,a) for a,b in gates])
    deletions=sum(bad(gates[:i]+gates[i+1:]) is not None for i in range(33))
    require(reverse is not None and swap is not None and deletions==33, "negative control")
    print("Negative controls, first failing weight-six input for reversed order",reverse,
          "and reversed directions",swap,"single deletions rejected",deletions)
