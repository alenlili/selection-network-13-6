"""Independent completeness check for a 12/6/26 live DAG, conditional on L1's
certified coverage of profiles at every optimal depth. No producer routines.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TREE = HERE.parent / "l1/u12_6.tree"
GRAPH = HERE / "half12.graph"
EXPECTED = "49538570cefd901c40786c2c596a7dfd5a38d8069c143a17b5599b613c088773"
ROOT = frozenset(z for z in range(4096) if z.bit_count() == 6)
PAIRS = tuple(combinations(range(12), 2))
SPREAD = [sum(((z >> i) & 1) << (10*i) for i in range(12)) for z in range(4096)]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def profile(rows):
    # Packed counts, each at most 924 < 2^10. No hash as equality oracle.
    packed = sum(SPREAD[z] for z in rows)
    return tuple(sorted((packed >> shift) & 1023 for shift in range(0, 120, 10)))


def step(rows, a, b):
    x, y = 1 << a, 1 << b
    both = x | y
    return frozenset(z ^ both if z & both == x else z for z in rows)


def profiles(path):
    data = path.read_bytes()
    check(sha256(data).hexdigest() == EXPECTED, "L1 premise digest")
    check(data[:7] == b"T14\x01\x0c\x06\x1a", "tree header")
    pos = iter(data[7:])
    table = [set() for _ in range(27)]
    count = [0, 0]

    def visit(h, rows):
        count[0] += 1
        for tag in pos:
            if tag in (0, 255):
                if tag == 255:
                    table[h].add(profile(rows))
                    count[1] += 1
                return
            i, j = divmod(tag, 16)
            check(0 <= i < j < 12 and h < 25, "bad tree edge")
            visit(h+1, step(rows, i, j))
        raise ValueError("truncated tree")

    visit(0, ROOT)
    check(next(pos, None) is None, "trailing tree")
    table[26].add((0,)*6+(1,)*6)
    check(sum(map(len, table)) == 2121 and all(table), "profile count")
    print("L1 u12_6.tree", EXPECTED)
    print("explicit", count[0], "explicit_live", count[1], "profiles", sum(map(len, table)))
    return table


def verify(path, table):
    data = path.read_bytes()
    rows = iter(data.splitlines())
    n, k, m, root = map(int, next(rows).split())
    check((n, k, m) == (12, 6, 26), "parameters")
    adj, ids = {}, {root}
    for i, line in enumerate(rows, 2):
        u, v, a, b, *p = map(int, line.split())
        check(u >= 0 and v >= 0 and 0 <= a < 12 and 0 <= b < 12 and a != b,
              f"bad edge {i}")
        check(sorted(p) == list(range(12)), f"bad permutation {i}")
        ids.update((u, v))
        if a > b:  # standardize this edge independently
            a, b = b, a
            p[a], p[b] = p[b], p[a]
        row = adj.setdefault(u, {})
        check((a, b) not in row, f"duplicate {i}")
        row[a, b] = (v, p)

    stats = Counter()

    @cache
    def possible(h, X):
        if profile(X) not in table[h]:
            return False
        if h == 26:
            return len(X) == 1
        stats["extra_state"] += 1
        return any(possible(h+1, step(X, a, b)) for a, b in PAIRS)

    frontier, seen = {root: ROOT}, set()
    for h in range(27):
        following = {}
        for u, X in frontier.items():
            check(u not in seen and profile(X) in table[h], f"node {u} depth/profile")
            seen.add(u)
            out = adj.get(u, {})
            check(bool(out) == (h < 26), f"leaf depth at {u}")
            if h == 26:
                check(len(X) == 1, "non-singleton leaf")
                continue
            for a, b in PAIRS:
                x, y = 1 << a, 1 << b
                patterns = {z & (x | y) for z in X}
                if x not in patterns or y not in patterns:
                    check((a, b) not in out, f"inactive edge {u}")
                    stats["inactive"] += 1
                    continue
                Y = step(X, a, b)
                if (a, b) not in out:
                    if profile(Y) not in table[h+1]:
                        stats["profile"] += 1
                    else:
                        check(not possible(h+1, Y), f"missing viable pair at {u} {a}:{b}")
                        stats["continued"] += 1
                    continue
                v, p = out[a, b]
                moved = frozenset(sum((z >> i & 1) << p[i] for i in range(12)) for z in Y)
                check(following.setdefault(v, moved) == moved, f"image mismatch {u}->{v}")
                stats["edge"] += 1
        frontier = following
    check(not frontier and seen == ids, "unreachable component")
    print("graph", sha256(data).hexdigest())
    print("nodes", len(ids), "pairs", len(adj)*66, "kept", stats["edge"],
          "inactive", stats["inactive"], "profile", stats["profile"],
          "continued", stats["continued"], "extra states", stats["extra_state"])
    print("verified relative to L1 profile coverage and optimality")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, nargs="?", default=GRAPH)
    parser.add_argument("--tree", type=Path, default=TREE)
    cfg = parser.parse_args()
    try:
        verify(cfg.graph, profiles(cfg.tree))
    except ValueError as err:
        sys.exit(f"REJECT: {err}")
