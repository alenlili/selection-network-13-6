"""Small deterministic checks of the L4 examples. Python 3.10+, standard library.
The external optimum values and universal statements are not proved by this script.
"""
from itertools import combinations

# The last four tables are from L1 and Oliveira's SNpy.
# See README.md and SNpy-LICENSE.txt for sources.
EIGHT = "0:1 0:2 3:4 0:3 3:5 6:7 3:6 5:7 5:6 1:6 1:5 2:5 1:2 4:2"
NINE = "0:1 2:3 4:5 6:7 2:4 4:6 6:8 8:1 2:8 4:8 0:6 6:8 3:8 3:6 5:6 3:5 7:5"
SIX = "0:1 2:3 1:3 1:4 2:5 0:5 0:2 1:2 4:5 3:4"
TWELVE = """0:1 2:3 0:2 1:3 1:2 4:5 6:7 4:6 1:4
4:8 5:7 2:7 2:9 5:6 0:5 3:6 3:10 3:4 4:5 2:4 4:11 5:9 4:5 5:8 5:10 5:11"""
THIRTEEN = """0:4 3:6 11:12 7:9 1:10 3:5 6:10 2:8 0:7 5:7
4:9 8:12 2:11 4:8 3:4 1:11 4:11 1:4 9:12 6:9
0:6 2:6 9:10 7:11 8:9 4:5 6:7 5:6 7:8 6:7"""
FOURTEEN = """7:11 2:6 3:13 0:10 4:8 5:9 2:4 9:11 0:3 10:13 0:2 11:13 1:12
5:7 6:8 6:7 3:6 7:10 2:5 8:11 1:3 10:12 4:7 6:9 5:8 3:5 8:10 4:6 7:9 6:7 5:6 7:8 6:7"""


def require(test, *why):
    if not test:
        raise ValueError(why)


def parse(s):
    return [tuple(map(int, w.split(":"))) for w in s.split()]


def run(x, gates):
    for i, j in gates:
        if (x >> i) & 1 and not (x >> j) & 1:
            x ^= (1 << i) | (1 << j)
    return x


def layer(lines, k):
    return [sum(1 << j for j in ones) for ones in combinations(lines, k)]


def path(gates, x, side):
    hits = []
    for pos, g in enumerate(gates):
        if x in g:
            hits.append(pos)
            x = g[side]
    return x, hits


def verify(n, weights, gates, length, expected=None, all_inputs=True):
    require(len(gates) == length, n, len(gates))
    require(all(i != j and 0 <= min(i, j) and max(i, j) < n for i, j in gates), n)
    targets = {k: run((1 << k) - 1, gates) for k in weights}
    if all_inputs:
        rows = range(1 << n)
    else:
        rows = [x for k in weights for x in layer(range(n), k)]
    for x in rows:
        y = run(x, gates)
        for k, t in targets.items():
            require((y & t).bit_count() == min(k, x.bit_count()), n, k, x, y)
    ds = [[len(path(gates, x, side)[1]) for x in range(n)] for side in (0, 1)]
    sig = tuple((max(d), d.count(3)) for d in ds)
    if expected is not None:
        require(sig == expected, n, sig, expected)
    print(f"n={n}, ranks={weights}, gates={length}, rows={len(rows)}, targets={targets}, (max,#3)={sig}")
    return targets


def split(gates, head, z):
    # Bring the indicated independent source gates forward, then their join.
    rest = list(gates)
    for g in head:
        p = rest.index(g)
        require(all(set(h).isdisjoint(g) for h in rest[:p]), "order", g)
        rest.pop(p)
    p = next(j for j, g in enumerate(rest) if z in g)
    i, j = rest[p]
    partner = i if j == z else j
    swap = {i: j, j: i} if j == z else {}
    suffix = [tuple(swap.get(a, a) for a in h) for h in rest[p + 1:]]
    require(all(z not in g for g in suffix), "more contacts", z)
    return rest[:p], partner, suffix


def check_mark(n, weights, gates, z, b, c, a=None, negative=False):
    lines = [i for i in range(n) if i != z]
    source = [] if a is None else [(a, b)]
    head = [(z, b), (z, c)] if a is None else [(z, c), (a, b), (z, a)]
    p, slot, r = split(gates, head, z)
    core = p + r
    base = source + core
    support = {b, c} if a is None else {a, b, c}
    targets = {}
    defects = set()
    counts = []
    for k in weights:
        rows = layer(lines, k)
        target, = {run(x, base) for x in rows}
        targets[k] = target
        wrong = [x for x in rows if run(x, core) != target]
        defects.update(wrong)
        if source:
            require(all((x >> a) & 1 and not (x >> b) & 1 for x in wrong), "source")
            require({run(x, [(a, c)] + core) for x in rows} == {target}, "other source")
        more = [x for x in layer(lines, k - 1) if all((x >> h) & 1 for h in support)]
        for x in more:
            y = run(x, source + p)
            require(y == run(x, p) and not (y >> slot) & 1, "slot", x, y)
            require(run(y | (1 << slot), r) == target, "repair", x)
        lift = head + p + [(z, slot)] + r
        require(len(lift) == len(gates) and len(base) + 3 == len(lift), "size")
        require({run(x, lift) for x in layer(range(n), k)} == {target}, "reverse", n)
        counts.append((len(rows), len(wrong), len(more)))
    J = [h for h in lines if all(not (x >> h) & 1 for x in defects)]
    if source:
        require(defects and c in J and b in J, "defects", n)
    else:
        require(not defects, "type I")
    print(f"  mark {head}, before={len(p)} after opening, slot={slot}, counts={counts}, J={J if source else '-'}")
    expected = {
        6: (6, 4, [(10, 1, 0), (5, 0, 1)], [0, 2, 5]),
        8: (1, 3, [(35, 0, 5)], lines),
        12: (11, 5, [(462, 8, 28)], [1, 3]),
        14: (7, 0, [(1716, 26, 120)], [6, 8]),
    }
    require((len(p), slot, counts, J) == expected[n], n, "mark data")

    if negative:
        # Try every spare input and every wire at this cut on the 12-wire example.
        k, = weights
        t = targets[k]
        ordinary = layer(range(n), k)
        misses = {}
        for h in lines:
            if h in (a, b):
                continue
            extras = [x for x in layer(lines, k - 1) if all((x >> v) & 1 for v in (a, b, h))]
            for v in lines:
                valid = all(not (y >> v) & 1 and run(y | (1 << v), r) == t
                            for y in (run(x, p) for x in extras))
                trial = [(z, h), (a, b), (z, a)] + p + [(z, v)] + r
                failed = next((x for x in ordinary if run(x, trial) != t), None)
                require((failed is None) == (valid and h in J), "two tests", h, v)
                if valid != (h in J):
                    misses.setdefault((h in J, valid), (h, v, failed))
        require(misses == {(True, False): (1, 1, 63), (False, True): (8, 5, 3857)}, "negative cases", misses)
        print("  tests (source,repair) -> (spare,slot,failed input)", misses)


def boundary_19():
    # A self-contained example for the structural statement, with no size claim.
    blocks = (0, 4, 8, 12)
    prefix = []
    for i in blocks:
        prefix += [(i, i+1), (i+2, i+3), (i+1, i+3)]
    prefix += [(16, 17)]
    low_pairs = [(i, i+2) for i in blocks]
    gather = low_pairs + [(i+2, i+1) for i in blocks[1:]] + [(5, 9), (9, 13)]
    head = [(13, 18), (18, 17), (17, 3)]
    gates = prefix + gather + head
    # Retire each low against a minimum of four free wires, then the remaining highs.
    lows = [0, 4, 8, 12, 16, 13]
    highs = [7, 11, 15]
    free = sorted(set(range(19)) - set(lows + highs + [3]))
    for i in lows:
        gates += [(free[0], j) for j in free[1:4]] + [(i, free[0])]
    for i in highs:
        gates += [(j, free[0]) for j in free[1:]] + [(free[0], i)]
    return gates, prefix, gather, head


def contraction(gates, x):
    # Route the largest key on a fixed physical wire x, renaming each bypass.
    names = list(range(1 + max(max(g) for g in gates)))
    out = []
    for i, j in gates:
        if names[i] == x:
            names[i], names[j] = names[j], names[i]
        elif names[j] != x:
            out.append((names[i], names[j]))
    return out


def check_boundary():
    nine = parse(NINE)
    for e, mate, expected in [(2,3,4), (4,5,4), (6,7,3)]:
        require(path(nine[4:6], e, 1)[0] == 6, "small boundary", e)
        lower = contraction(nine, e)
        require(len(lower) == 15 and len(path(lower, mate, 1)[1]) == expected, "small deletion", e)
    gates, prefix, gather, head = boundary_19()
    verify(19, (4,), gates, 76, ((3, 16), (3, 19)), all_inputs=False)
    first = len(prefix + gather + head) - 1
    require(min(path(gates, i, 1)[1][-1] for i in range(19)) == first, "first")
    costs = []
    for i in (4, 8, 12):
        for e, x, y, j in ((i, i, i+1, 1), (i+2, i+2, i+3, 1), (i+1, i, i+2, 2)):
            f, hits = path(gather, e, 1)
            require(f == 13, "gather", i, e)
            base = contraction(gates, x)
            require(len(gates)-len(base) == 3, "first contraction")
            d = len(path(base, y, 1)[1])
            require(d == j-1 + len(hits) + 3, "second contraction", x, y, d)
            costs.append(d)
    require(costs == [7]*6 + [6]*3, costs)
    print("  nine high paths after a first high deletion", costs)


def main():
    g = parse(EIGHT)
    verify(8, (4,), g, 14, ((3, 2), (2, 0)))
    check_mark(8, (4,), g, 0, 1, 2)
    verify(9, (4,), parse(NINE), 17, ((3, 6), (2, 0)))
    g = [(j, i) for i, j in parse(SIX)]
    verify(6, (2, 4), g, 10, ((3, 5), (3, 4)))
    check_mark(6, (2, 4), g, 3, 0, 2, 1)
    g = parse(TWELVE)
    verify(12, (6,), g, 26, ((3, 8), (3, 8)))
    check_mark(12, (6,), g, 0, 3, 1, 2, negative=True)
    verify(13, (6,), parse(THIRTEEN), 30, ((3, 12), (3, 13)))
    g = parse(FOURTEEN)
    verify(14, (7,), g, 33, ((3, 12), (3, 12)))
    check_mark(14, (7,), g, 2, 8, 6, 4)
    for x in range(16):
        left = [(0, 1), (2, 3), (0, 3)]
        right = [(0, 3), (0, 1), (2, 3)]
        for gs in (left, right):
            y = run(x, gs)
            require(run(y, left) == run(y, right) == y, "image", x)
    check_boundary()
    print("PASS finite L4 examples")


if __name__ == "__main__":
    main()
