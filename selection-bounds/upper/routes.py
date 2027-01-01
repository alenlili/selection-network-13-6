"""Check five further witnesses, their route counts and the 14-wire base."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
root = Path(__file__).resolve().parent

def parse(s):
    return [tuple(map(int, t.split(':'))) for t in s.split()]

def check(n, k, seq, size):
    if len(seq) != size:
        raise ValueError('size')
    M = (1 << (1 << n)) - 1
    cols = [(M // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(n)]
    d = [0] * n
    for i, j in seq:
        if not (0 <= i < n and 0 <= j < n and i != j):
            raise ValueError('invalid wires')
        cols[i], cols[j] = cols[i] & cols[j], cols[i] | cols[j]
        d[i] = d[j] = 1 + max(d[i], d[j])
    # Each bit position is a complete input. The output must be ordered across the two groups.
    if any(cols[j] & ~cols[i] for i in range(k) for j in range(k, n)):
        raise ValueError('selection failure')
    h = []
    for pol in (0, 1):
        lengths = []
        for i in range(n):
            r = 0
            for g in seq:
                if i in g:
                    r += 1
                    i = g[pol]
            lengths.append(r)
        if min(lengths) < 2 or max(lengths) > 4:
            raise ValueError(lengths)
        h.append(tuple(lengths.count(j) for j in (2,3,4)))
    print(n, k, size, 'depth', max(d), 'rows', 1 << n, 'low/high', h)
    return tuple(h)

def run():
    lines = (root/'other157.txt').read_bytes()
    print('other157.txt sha256', sha256(lines).hexdigest())
    tables = [parse((root/'u15_7.txt').read_text())] + [parse(s) for s in lines.decode().splitlines()]
    signatures = [check(15, 7, s, 37) for s in tables]
    if len(signatures) != 6 or len(set(signatures)) != 6:
        raise ValueError('signatures')
    ext = tables[-1]
    added = [(m+1,i,j) for m,(i,j) in enumerate(ext) if 0 in (i,j)]
    if added != [(1,12,0),(9,6,0),(13,8,0),(19,2,0)]:
        raise ValueError(added)
    base = [(i-1,j-1) for i,j in ext if 0 not in (i,j)]
    print('after dropping', added)
    check(14, 6, base, 33)
    print('base', ' '.join(f'{a}:{b}' for a,b in base))

if __name__ == '__main__':
    run()
