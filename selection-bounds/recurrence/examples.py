"""Finite witnesses for four-step. All binary inputs, both path signs, every pair.

Gate tables are hex digits, low port then high port. See the paper and the
SNpy license for the source of each witness. Python 3.10+, standard library.
"""
from itertools import combinations


# name, n, k, gate count, output mask, (#low1, #low3, #high3, max Q-, max Q+), gates
CASES = [
    ("eight", 8, 4, 14, 27, (0, 0, 2, 5, 6),
     "1020433053766375656151522124"),
    ("nine", 9, 4, 17, 480, (0, 0, 6, 5, 6),
     "0112345646470427242338134634354548"),
    ("five-cap", 12, 5, 26, 3968, (0, 0, 10, 5, 8),
     "012313145678683869163649ab3a4a044a459b59255a5767696a"),
    ("five-single", 12, 5, 26, 2243, (2, 8, 9, 6, 7),
     "ab89674523539786425296266b37362a599aa691a1a010318141"),
    ("five-both", 12, 5, 27, 3968, (1, 0, 12, 6, 8),
     "0123131456786838691636493b3aab4a044a459b59255a5767696a"),
    ("six-min", 12, 6, 26, 4032, (0, 6, 8, 6, 6),
     "0123456702135728590539785a37137a7b17474667266b563637"),
    ("six-four", 12, 6, 27, 4032, (0, 4, 9, 7, 7),
     "0123456702135728590539785a37137a1b7b14474667266b563637"),
    ("thirteen", 13, 6, 30, 8064, (0, 12, 13, 6, 7),
     "0436bc791a356a280757498c2b48341b4b149c6906269a7b894567567867"),
    ("fourteen-six", 14, 6, 33, 63, (0, 12, 12, 6, 7),
     "261ac94841d3dc3957a876375270a174b4a58012d585656cc483c361c1239291b1"),
    ("fourteen-half", 14, 7, 33, 16256, (0, 12, 12, 7, 7),
     "7b263d0a4859249b03ad02bd1c576867367a258b13ac476958358a467967567867"),
]


def require(ok, *msg):
    if not ok:
        raise ValueError(msg)


def check_table(n, k, target, gates):
    require(target.bit_count() == k and target < 1 << n, "target")
    require(all(0 <= i < n and 0 <= j < n and i != j for i, j in gates), "gate syntax")
    columns = tuple((1 << i, 1 << j) for i, j in gates)
    for row in range(1 << n):
        y = row
        for lo, hi in columns:
            if (y & lo) and not (y & hi):
                y ^= lo | hi
        require((target & y).bit_count() == min(k, row.bit_count()), "output", row, y)


def lengths(n, gates, side):
    d = [0] * n
    for pair in reversed(gates):
        i, j = pair
        d[i] = d[j] = 1 + d[pair[side]]
    return d


def project(n, gates, side, pinned):
    # Labels follow surviving inputs, not the physical output numbering.
    live = [None if x in pinned else x for x in range(n)]
    small = []
    for pair in gates:
        i, j = pair
        a, b = live[i], live[j]
        if a is None or b is None:
            live[pair[side]] = None
            live[pair[1-side]] = b if a is None else a
        else:
            small.append((a, b))
    return small


def hh(n, gates, low):
    seen = set()
    high = {}
    groups = []
    for i, j in gates:
        if i in high and j in high:
            groups.append((low[high[i]], low[high[j]]))
        high.pop(i, None)
        high.pop(j, None)
        if i not in seen and j not in seen:
            high[j] = i
        seen.update((i, j))
    return groups


def main():
    total = 0
    for name, n, k, length, target, expected, code in CASES:
        gates = [divmod(x, 16) for x in bytes.fromhex(code)]
        require(len(gates) == length, name, "length")
        check_table(n, k, target, gates)
        total += 1 << n
        low, high = (lengths(n, gates, side) for side in (0, 1))
        require(1 <= min(low + high) and max(low + high) <= 3, name, "range")
        profile = [low.count(1), low.count(3), high.count(3)]
        for e in (0, 1):
            peak = 0
            for x, y in combinations(range(n), 2):
                reduced = project(n, gates, e, {x, y})
                first = project(n, gates, e, {x})
                second = project(n, first, e, {y})
                require(reduced == second, name, e, x, y)
                peak = max(peak, length-len(reduced))
                if e == 0 and max(low) == 2:
                    require(sum(v > 2 for v in lengths(n, reduced, 0)) <= 4, "two deletions")
            profile.append(peak)
        require(tuple(profile) == expected, name, profile)
        if name == "six-min":
            require(hh(n, gates, low) == [(3, 3), (3, 2)], "HH exception")
            # Prefixing the optimum with either source gives a common suffix
            # of total cost 27, with the same prescribed output.
            for b in (1, 2):
                check_table(n, k, target, [(0, b)] + gates)
                total += 1 << n
        print(name, (n, k, length), "output", target, "profile", tuple(profile))
    print("PASS four-step witnesses", len(CASES), "base tables and two replacements, rows", total)


if __name__ == "__main__":
    main()
