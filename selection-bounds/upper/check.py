"""Verify fixed output groups, comparator counts and parallel depths directly."""
from pathlib import Path
from hashlib import sha256
from math import comb

def verify(n, k, size, depth):
    file = Path(__file__).resolve().parent / f'u{n}_{k}.txt'
    data = file.read_bytes()
    layers = [[tuple(map(int, g.split(':'))) for g in line.split()]
              for line in data.decode('ascii').splitlines()]
    if len(layers) != depth or sum(map(len, layers)) != size:
        raise ValueError((n, k, 'dimensions'))
    ready = [0] * n
    seq = []
    for layer, gates in enumerate(layers, 1):
        used = set()
        if not gates:
            raise ValueError('empty layer')
        for a, b in gates:
            if not (0 <= a < n and 0 <= b < n and a != b and not {a,b} & used):
                raise ValueError(('wires', layer, a, b))
            used.update((a,b))
            ready[a] = ready[b] = max(ready[a], ready[b]) + 1
            if ready[a] != layer:
                raise ValueError('not earliest grouping')
            seq.append((a,b))
    # Test the weight-k layer independently by simulating masks.
    target = (1 << k) - 1
    count = 0
    masks = [(1 << a, 1 << b) for a,b in seq]
    for x in range(1 << n):
        if x.bit_count() != k:
            continue
        y = x
        for lo, hi in masks:
            if y & lo and not y & hi:
                y ^= lo | hi
        if y != target:
            raise ValueError(('wrong target', x, y))
        count += 1
    if count != comb(n, k):
        raise ValueError('wrong count')
    # Use scalar compare-exchanges to replay the whole cube.
    for x in range(1 << n):
        row = [(x >> i) & 1 for i in range(n)]
        for a, b in seq:
            if row[a] > row[b]:
                row[a], row[b] = row[b], row[a]
        if min(row[:k]) < max(row[k:]) or sum(row[:k]) != min(k, x.bit_count()):
            raise ValueError(('wrong order', x, row))
    print(file.name, 'L', size, 'D', depth, 'widths', list(map(len, layers)),
          'target', target, 'weight', count, 'cube', 1 << n, 'sha256', sha256(data).hexdigest())

if __name__ == '__main__':
    for args in [(16,8,42,11), (15,7,37,12), (15,6,37,9), (16,6,40,9), (16,7,41,11)]:
        verify(*args)
