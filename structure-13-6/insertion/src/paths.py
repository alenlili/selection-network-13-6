"""Contraction diagnostics. A gate a:b sends min to a, zero-based."""
from functools import cache
from pathlib import Path
import json


def require(condition, msg="check failed"):
    if not condition:
        raise ValueError(msg)


def read(s):
    return tuple(tuple(map(int, w.split(':'))) for w in s.split())


def show(g):
    return ' '.join(f'{a}:{b}' for a, b in g)


@cache
def layer(n, k):
    rows = [x for x in range(1 << n) if x.bit_count() == k]
    return (tuple(sum(1 << i for i, x in enumerate(rows) if x >> a & 1)
                  for a in range(n)), (1 << len(rows)) - 1)


def check(n, k, g):
    """Return the list of (gate index, reversed?) for all uniform comparisons."""
    orig, mask = layer(n, k)
    val = list(orig)
    dead = []
    for t, (a, b) in enumerate(g):
        require(0 <= a < n and 0 <= b < n and a != b, 'invalid gate')
        x, y = val[a], val[b]
        if not (x & ~y and y & ~x):
            dead.append((t, bool(x & ~y)))
        val[a], val[b] = x & y, x | y
    require(all(x in (0, mask) for x in val) and val.count(mask) == k, 'selection')
    return tuple(dead)


def erase(g, t, reverse):
    a, b = g[t]
    z = {a: b, b: a} if reverse else {}
    return g[:t] + tuple((z.get(x, x), z.get(y, y)) for x, y in g[t+1:])


def lengths(n, g):
    """For every polarity e, future length when forced always to follow output e."""
    row = [[0]*n, [0]*n]
    for a, b in reversed(g):
        row[0][a] = row[0][b] = 1 + row[0][a]
        row[1][a] = row[1][b] = 1 + row[1][b]
    return row


def remove(n, g, e, i):
    """Splice a complete e-path. Record the surviving opponent edges."""
    ix = list(range(n-1))
    ix.insert(i, None)
    edge = list(range(n-1))
    out, marks = [], []
    for a, b in g:
        x, y = ix[a], ix[b]
        if x is None or y is None:
            q = x if y is None else y
            marks.append(edge[q])
            ix[a], ix[b] = (q, None) if e else (None, q)
        else:
            edge[x] = n - 1 + 2*len(out)
            edge[y] = edge[x] + 1
            out.append((x, y))
    return tuple(out), tuple(marks)


def samples():
    root = Path(__file__).resolve().parents[2]
    for j,line in enumerate((root/'classifier/witnesses.txt').read_text(encoding='ascii').splitlines(),1):
        yield f'type-{j}',read(line)
    for p in sorted((root/'select14/runs').glob('upper33*.txt')):
        g = read(p.read_text())
        require(len(g) == 33 and not check(14, 6, g))
        for i, t in enumerate(lengths(14, g)[0]):
            if t == 3:
                yield f'{p.stem}-{i}', remove(14, g, 0, i)[0]


def census(n, k, g):
    from collections import Counter
    require(not check(n, k, g))
    base = lengths(n, g)
    print('path count', [sorted(Counter(row).items()) for row in base])
    for e, row in enumerate(base):
        stat = Counter()
        for i, z in enumerate(row):
            if z < 3:
                continue
            b, marks = remove(n, g, e, i)
            require(z == len(marks) == len(set(marks)))
            dead = check(n-1, k-e, b)
            sig = z, len(dead), *map(max, lengths(n-1, b))
            stat[sig] += 1
        print(f'  e={e} (spent,dead,low,high)', sorted(stat.items()))


if __name__ == '__main__':
    for name, g in samples():
        print(name)
        census(13, 6, g)

