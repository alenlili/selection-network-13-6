"""Classify unlabeled three-gate prefix DAGs, keeping the two output ports distinct."""
from itertools import permutations, product, combinations
from witness import require, read, apply


def key(p):
    lines = [-1]*6
    parents = []
    for j, (a, b) in enumerate(p):
        parents.append((lines[a], lines[b]))
        lines[a], lines[b] = 2*j, 2*j+1
    result = []
    for order in permutations(range(3)):
        if any(x >= 0 and order.index(x//2) >= order.index(i)
               for i in order for x in parents[i]):
            continue
        def port(x):
            return -1 if x < 0 else 2*order.index(x//2) + (x & 1)
        result.append(tuple(tuple(sorted(map(port, parents[i]))) for i in order))
    return min(result)


def parse(s):
    return [(int(a), int(b)) for a, b in zip(s[::2], s[1::2])]


def catalogue():
    archetypes = {
        'three pairs': ['012345'],
        'like ports': ['012302','012313'],
        'overlap plus pair': ['010234','011234'],
        'triangle': ['010212','011201'],
        'opposite ports': ['012303','010213','010223','011231'],
        'chain': ['010203','011223'],
    }
    actual = {}
    for p in product(combinations(range(6), 2), repeat=3):
        y = set(range(64))
        for a,b in p:
            if {((v >> a) & 1) - ((v >> b) & 1) for v in y} != {-1, 0, 1}:
                break
            y = {apply([(a,b)], v) for v in y}
        else:
            actual.setdefault(key(p), p)
    want = {key(parse(s)): s for group in archetypes.values() for s in group}
    require(len(want) == 13 and set(actual) == set(want), 'catalogue incorrect')
    for group, codes in archetypes.items():
        print(group, len(codes), *codes)
    return archetypes




# 8-wire examples from the L3 pilot graph. The 10-wire four-gate block
# uses the path in work/lift9.log. The other 10/12/14-wire base orders use
# SNpy top5_of_10_L20D9, top6_of_12_L26D8 and top7_of_14_L33D9.
def launch(g, order):
    h = []
    for j in order:
        require(0 <= j < len(g) and j not in order[:len(h)], 'bad reordering')
        require(all(set(g[i]).isdisjoint(g[j]) for i in range(j) if i not in order[:len(h)]),
                'gate dependencies')
        h.append(g[j])
    return h + [q for i, q in enumerate(g) if i not in order]


def bases():
    k8 = read('0:1 0:2 1:2 1:3 4:5 0:4 2:5 2:4 1:2 2:6 2:7 3:4 3:6 3:7')
    k10 = read('0:9 1:9 0:1 1:2 3:4 3:5 3:0 4:5 5:9 4:6 4:1 5:0 6:2 6:1 5:6 0:1 0:6 0:7 7:8 7:6')
    d10 = read('2:6 6:9 0:4 1:5 0:2 5:8 2:5 3:4 1:6 6:7 0:2 5:7 4:9 2:6 4:8 1:3 5:6 3:6 3:4 4:5')
    d12 = read('3:7 4:8 9:10 1:2 1:3 8:10 2:7 4:9 2:3 8:9 2:4 7:9 1:8 3:10 5:7 4:6 3:11 0:8 0:3 8:11 4:5 6:7 5:8 3:6 5:6 3:8')
    d14 = read('7:11 2:6 3:13 0:10 4:8 5:9 2:4 9:11 0:3 10:13 0:2 11:13 1:12 5:7 6:8 6:7 3:6 7:10 2:5 8:11 1:3 10:12 4:7 6:9 5:8 3:5 8:10 4:6 7:9 6:7 5:6 7:8 6:7')
    # The two different four-gate block prefixes yield the same 4-wire image.
    yield 8, [read('0:1 2:3 4:5 0:2 0:4 1:3 1:2 3:4 6:7 1:6 2:7 2:3 6:5 6:3'),
              read('0:1 2:3 0:2 0:4 1:3 1:4 4:3 2:5 1:2 2:6 2:7 4:5 4:6 4:7'),
              read('0:1 0:2 3:4 0:3 1:2 1:3 2:4 2:5 1:2 2:6 2:7 3:5 3:6 3:7'),
              k8, parse('01021312') + k8[4:]]
    yield 10, [launch(d10,[0,2,3]), launch(d10,[0,2,4]), d10, k10,
               read('0:1 0:2 1:9 1:2') + k10[4:]]
    yield 12, [d12, launch(d12,[0,3,4])]
    yield 14, [d14, launch(d14,[1,4,6])]


def cube(p):
    return {apply(p, x) for x in range(64)}


def rename(p, label):
    return [(label[i], label[j]) for i, j in p]


def transfer(n, p, base):
    used = list(dict.fromkeys(i for g in base[:3] for i in g))
    names = used + [i for i in range(n) if i not in used]
    h = rename(base, [names.index(i) for i in range(n)])
    target = cube(p)
    for perm in permutations(range(len(used))):
        r = rename(h, list(perm)+list(range(len(used),n)))
        if cube(r[:3]) == target:
            return p+r[3:]
    raise ValueError((p, base))


def check_selector(n, p):
    require(len(p) == {8:14,10:20,12:26,14:33}[n], 'size')
    require(all(0 <= a < n and 0 <= b < n and a != b for a,b in p), 'gate')
    target = apply(p, (1 << (n//2))-1)
    for x in range(1 << n):
        y = apply(p,x)
        require(y.bit_count() == x.bit_count() and
                (y&target).bit_count() == min(x.bit_count(),n//2), f'failure {x}')
    return target


def verify():
    cat = catalogue()
    require(cube(parse('01023413')) == cube(parse('01021314')), 'four-gate image')
    # For a negative result, check cube equality, independently of any witness.
    for kind in ('triangle','opposite ports'):
        words=cat[kind]
        for code in words:
            target=cube(parse(code))
            require(any(cube(rename(parse(words[0]), pi)) == target
                        for pi in permutations(range(4))), 'image transfer')
    for n, family in bases():
        total = 0
        for gates, (kind, words) in zip(family, cat.items()):
            check_selector(n,gates)
            for code in words:
                p = parse(code)
                try:
                    h = transfer(n,p,gates)
                except ValueError:
                    h = transfer(n,p,[(b,a) for a,b in gates])
                goal = check_selector(n,h)
                print(n, code, goal, ' '.join(f'{a}:{b}' for a,b in h))
                total += 1
        require(total == (11 if n <= 10 else 3), 'example count')
        print('verified examples', n, total)


if __name__ == '__main__':
    verify()
