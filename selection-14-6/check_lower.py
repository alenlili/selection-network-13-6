"""Check a closed set of prefixes excluding U_6(14) <= 32. Python 3.10+.

Base lower bounds (13,6) >= 30, (13,5) >= 29 and (12,4) >= 26
are mathematical inputs, not derived by this checker. See the proof.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

WIRES = range(14)
PAIRS = tuple(combinations(WIRES, 2))
DIGITS = '0123456789abcd'
INPUTS = tuple(combinations(WIRES, 6))
ONES = (1 << len(INPUTS)) - 1
ROOT = tuple(int(''.join('1' if i in row else '0' for row in INPUTS), 2)
             for i in WIRES)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_prefix(word):
    if word == '*':
        return ()
    require(0 < len(word) < 64 and len(word) % 2 == 0, 'bad prefix length')
    seq = tuple((DIGITS.index(i), DIGITS.index(j))
                for i, j in zip(word[::2], word[1::2]))
    require(all(i != j for i, j in seq), 'self-comparison')
    return seq


def step(cols, pair):
    i, j = pair
    x, y = cols[i], cols[j]
    out = list(cols)
    out[i], out[j] = x & y, x | y
    # Masks on the original layer for the two distinct unequal input patterns.
    return tuple(out), (x ^ out[i], y ^ out[i])


def rows(cols):
    # Tuples of bits, in the specified column order. Forget input multiplicities.
    return frozenset(zip(*(format(x, '03003b') for x in cols)))


def pin_ok(code, history, cols):
    names = tuple(DIGITS.index(i) for i in code[1:])
    if code[0] == '-' and len(names) == 1:
        domain, base = ONES ^ ROOT[names[0]], 30
        fixed = sum(c != 0 and (c & domain) == 0 for c in cols)
    else:
        require(code[0] == '+' and len(names) in (1, 2)
                and len(set(names)) == len(names), 'bad pin')
        domain = ONES
        for i in names:
            domain &= ROOT[i]
        base = 29 if len(names) == 1 else 26
        fixed = sum(c != ONES and (c & domain) == domain for c in cols)
    erased = sum(not (domain & x and domain & y) for x, y in history)
    return base + erased + fixed > 32


def check(path):
    lines = path.read_text(encoding='ascii').splitlines()
    data = []
    for line in lines:
        fields = line.split()
        require(len(fields) == 92, 'expected one prefix and 91 branches')
        prefix = read_prefix(fields[0])
        cols, trace = ROOT, ()
        for pair in prefix:
            cols, patterns = step(cols, pair)
            trace += (patterns,)
        image = rows(cols)
        require(len(image) >= 2, 'singleton prefix')
        data.append((cols, trace, image, fields[1:]))
    require(data and not data[0][1], 'missing empty prefix')
    stats = Counter()
    depths = Counter()
    for r, (cols, trace, image, reasons) in enumerate(data):
        depths[len(trace)] += 1
        for pair, code in zip(PAIRS, reasons):
            child, patterns = step(cols, pair)
            where = f'prefix {r}, gate {pair}, reason {code}'
            if code == '=':
                require(0 in patterns, where)
                stats['permutation'] += 1
            elif code[0] in '+-':
                require(pin_ok(code, trace + (patterns,), child), where)
                stats[{'-': 'one zero', '+': 'one one'}[code[0]]
                      if len(code) == 2 else 'two ones'] += 1
            else:
                index, digits = code.split('/')
                require(index.isdecimal() and int(index) < len(data), where)
                perm = tuple(DIGITS.index(c) for c in digits)
                require(sorted(perm) == list(WIRES), where)
                _, other, target, _ = data[int(index)]
                require(len(other) <= len(trace) + 1, where)
                require(rows([child[i] for i in perm]) == target, where)
                stats['equal image'] += 1
    require(sum(stats.values()) == 91 * len(data), 'incomplete coverage')
    print('prefixes by depth', dict(sorted(depths.items())))
    print('branches by reason', dict(sorted(stats.items())))
    print('prefixes', len(data), 'branches', sum(stats.values()))
    print('VERIFIED U_6(14) >= 33 given the three base bounds')


if __name__ == '__main__':
    require(len(sys.argv) <= 2, 'usage: python check_lower.py [closed32.txt]')
    check(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name('closed32.txt'))

