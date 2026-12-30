"""Direct binary checks. The 8-wire path was extracted from the pilot graph.
The 10-wire order comes from SNpy top5_of_10_L20D9.txt by commuting disjoint gates.
The 14-wire inputs are Oliveira's unmodified publication file supplied by path.
"""
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(s):
    return [tuple(map(int, p.split(':'))) for p in s.split()]


def apply(gates, x):
    for a, b in gates:
        if (x >> a) & 1 and not (x >> b) & 1:
            x ^= (1 << a) | (1 << b)
    return x


def verify(n, gates, size, third):
    require(len(gates) == size, 'length')
    for a, b in gates:
        require(0 <= a < n and 0 <= b < n and a != b, 'endpoints')
    s, = set(gates[0]) & set(gates[1])
    e = gates[0].index(s)
    next_wire = gates[1][e]
    require(next(j for j in range(2, size) if next_wire in gates[j]) + 1 == third, 'position')
    target = apply(gates, (1 << (n // 2)) - 1)
    for x in range(1 << n):
        y = apply(gates, x)
        require(y.bit_count() == x.bit_count(), 'weight')
        require((y & target).bit_count() == min(n // 2, x.bit_count()), f'failure {x}')
    print(n, size, 'contact', third, 'polarity', e, 'inputs', 1 << n, 'target', target)


def main(filename):
    verify(8, read('0:1 0:2 3:4 0:3 1:2 1:3 2:4 2:5 1:2 2:6 2:7 3:5 3:6 3:7'), 14, 4)
    verify(10, read('2:6 6:9 0:4 3:4 4:9 1:5 0:2 5:8 2:5 1:6 '
                    '6:7 0:2 5:7 2:6 4:8 1:3 5:6 3:6 3:4 4:5'), 20, 5)
    source = read(Path(filename).read_text(encoding='ascii'))
    # First source comparator is (7,11). Relabel it (0,2), then prepend (0,1).
    label = list(range(14))
    a, b = source[0]
    label[0], label[a] = label[a], label[0]
    q = label.index(2)
    label[b], label[q] = label[q], label[b]
    fixed = [(0, 1)] + [(label[i], label[j]) for i, j in source]
    require(fixed[:2] == [(0, 1), (0, 2)], 'prescribed prefix')
    verify(14, fixed, 34, 15)
    print(' '.join(f'{i}:{j}' for i, j in fixed))


if __name__ == '__main__':
    main(sys.argv[1])
