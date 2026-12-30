"""Build a closed list of prefixes at budget 32. Python 3.10+."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys

N, K = 14, 6
INPUTS = [v for v in range(1 << N) if v.bit_count() == K]
PAIRS = list(combinations(range(N), 2))
BITS = "0123456789abcd"
FULL = (1 << len(INPUTS)) - 1
C = tuple(sum(((v >> i) & 1) << t for t, v in enumerate(INPUTS)) for i in range(N))
PINS = [(FULL ^ C[i], 2, '-' + BITS[i]) for i in range(N)]
PINS += [(C[i], 3, '+' + BITS[i]) for i in range(N)]
PINS += [(C[i] & C[j], 6, '+' + BITS[i] + BITS[j]) for i, j in PAIRS]


def charge(cols, prev, up, down):
    # No incremental tracking of newly constant columns. Count them afresh.
    lost = []
    for a, (domain, cap, code) in zip(prev, PINS):
        a += not (domain & up and domain & down)
        lost.append(a)
        if code[0] == '-':
            t = sum(x != 0 and not (domain & x) for x in cols)
        else:
            t = sum(x != FULL and (domain & x) == domain for x in cols)
        if a + t > cap:
            return code
    return tuple(lost)


def label(cols):
    # Repeated rows are discarded before counting. No identification by statistics.
    streams = [format(x, '03003b') for x in cols]
    rows = set(zip(*streams))
    counts = [col.count('1') for col in zip(*rows)]
    scores = [0] * N
    for row in rows:
        on = [i for i, b in enumerate(row) if b == '1']
        weight = sum(counts[i]**3 for i in on)**2
        for i in on:
            scores[i] += weight
    order = sorted(range(N), key=lambda i: (counts[i], scores[i]))
    return frozenset(zip(*(streams[i] for i in order))), order


def build(out):
    queue = [('*', C, (0,) * len(PINS))]
    key, order = label(C)
    seen = {key: (0, order)}
    stats = Counter()
    n = 0
    for prefix, cols, loss in queue:
        if n % 100 == 0:
            print(n, len(queue), prefix, flush=True)
        if len(prefix) >= 64 or all(x in (0, FULL) for x in cols):
            raise ValueError(prefix)
        proof = [prefix]
        for i, j in PAIRS:
            x, y = cols[i], cols[j]
            up, down = x & ~y, y & ~x
            if not up or not down:
                proof.append('=')
                continue
            new = list(cols)
            new[i], new[j] = x & y, x | y
            decision = charge(new, loss, up, down)
            if isinstance(decision, str):
                proof.append(decision)
                continue
            key, order = label(new)
            if key not in seen:
                seen[key] = (len(queue), order)
                queue.append((prefix.lstrip('*') + BITS[i] + BITS[j], new, decision))
            index, target = seen[key]
            proof.append(str(index) + '/' + ''.join(BITS[order[target.index(k)]] for k in range(N)))
        stats.update(t[0] if '/' not in t else 'ref' for t in proof[1:])
        print(*proof, file=out)
        n += 1
    print(n, stats)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python build32.py NEW_OUTPUT_FILE')
    with Path(sys.argv[1]).open('x', encoding='ascii', newline='\n') as file:
        build(file)

