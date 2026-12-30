"""A marked 13-wire selector and fixed-output witnesses for both prefix directions.

All constructions use Oliveira's SNpy top7_of_14_L33D9.txt as their input.
"""
from pathlib import Path
from itertools import product
import sys
from witness import apply, read, require


def bring_first(gates, pair):
    j = gates.index(pair)
    require(all(set(x).isdisjoint(pair) for x in gates[:j]), 'cannot commute')
    return [pair] + gates[:j] + gates[j+1:]


def relabel(gates, names):
    return [(names[i], names[j]) for i, j in gates]


def move(gates, old, new):
    labels = list(range(14))
    for i, j in zip(old, new):
        p = labels.index(j)
        labels[i], labels[p] = labels[p], labels[i]
    return relabel(gates, labels)


def marked(source):
    # Source wire 1 touches just (1,12) and (1,3), always at a low output.
    # Rename old wires (1,0,12) to (0,1,2) and add one initial gate.
    first = bring_first(source, (1, 12))
    net = [(0, 1)] + move(first, [1, 0, 12], [0, 1, 2])
    contacts = [(i, a, b) for i, (a, b) in enumerate(net) if 0 in (a, b)]
    require(contacts[:2] == [(0, 0, 1), (1, 0, 2)] and len(contacts) == 3, 'path')
    i, a, b = contacts[2]
    require(a == 0, 'third contact must send min to 0')
    slot, mark = i-2, b-1
    base = [(u-1, v-1) for u, v in net if 0 not in (u, v)]
    require(len(base) == 31, 'marked size')
    for k, gates in [(7, base), (6, [(v, u) for u, v in base])]:
        want = apply(gates, (1 << k)-1)
        ordinary = extra = 0
        for x in range(1 << 13):
            if x.bit_count() == k:
                require(apply(gates, x) == want, 'ordinary failure')
                ordinary += 1
            elif x.bit_count() == 13-k and x & 3 == (3 if k == 7 else 0):
                y = apply(gates[:slot], x)
                require(((y >> mark) & 1) == 7-k, 'wrong bit at mark')
                require(apply(gates[slot:], y ^ (1 << mark)) == want, 'extra failure')
                extra += 1
        require((ordinary, extra) == (1716, 330), 'layer sizes')
        print('marked 13', k, 'ordinary', ordinary, 'extra', extra, 'slot', slot,
              'wire', mark, 'target', want)
        print(' '.join(f'{u}:{v}' for u, v in gates))


def fixed_groups(source):
    # Both swaps preserve the same underlying comparator graph. They change
    # the output colors of 5 and 9 independently while keeping (5,9) first.
    first = bring_first(source, (5, 9))
    for a_in, c_in in product((0, 1), repeat=2):
        h = first[:]
        for flip, (u, v) in [(a_in, (5, 7)), (1-c_in, (6, 9))]:
            if flip:
                j = h.index((u, v))
                names = list(range(14))
                names[u], names[v] = names[v], names[u]
                h[j:] = relabel(h[j:], names)
        require(h[0] == (5, 9), 'prescribed first gate')
        # Every other wire can play the role of the third distinct label.
        target = apply(h, 127)
        require(((target >> 5) & 1, (target >> 9) & 1) == (a_in, c_in), 'colors')
        for x in range(1 << 14):
            y = apply(h, x)
            require((y & target).bit_count() == min(x.bit_count(), 7), 'group failure')
        print('fixed colors 5 9', a_in, c_in, 'target', target, 'inputs', 1 << 14)


def verify(filename):
    source = read(Path(filename).read_text(encoding='ascii'))
    require(len(source) == 33, 'source size')
    marked(source)
    fixed_groups(source)


if __name__ == '__main__':
    verify(sys.argv[1])
