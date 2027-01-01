"""Check the local hypotheses on smaller tasks, without an insertion search.

Python 3.10+, standard library. The only external inputs are the two L1 trees
for 12 wires. As explained in the paper, L1 profile coverage is a premise.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse


N = 12
GATES = 26
ROOTS = {
    5: "a66c377fc5d86069c55f79d88b4ca0257bdb210a555ce5a2d4f5ece2c1f66922",
    6: "49538570cefd901c40786c2c596a7dfd5a38d8069c143a17b5599b613c088773",
}
DEFAULT = Path(__file__).resolve().parents[1] / "data/l1"
PAIRS = tuple(combinations(range(N), 2))
# A set of binary words is an integer. Bit z corresponds to word z.
ONES = tuple(sum(1 << z for z in range(1 << N) if z >> i & 1) for i in range(N))
BAD = {(i, j): ONES[i] & ~ONES[j] for i in range(N) for j in range(N) if i != j}
SHIFT = {(i, j): (1 << j) - (1 << i) for i, j in PAIRS}
LAYER = {k: sum(1 << z for z in range(1 << N) if z.bit_count() == k) for k in ROOTS}


def require(ok, *msg):
    if not ok:
        raise ValueError(msg)


def step(rows, i, j):
    # i < j and the minimum goes to i. The union deduplicates equal rows.
    bad = rows & BAD[i, j]
    return (rows ^ bad) | (bad << SHIFT[i, j])


def counts(rows):
    return tuple((rows & x).bit_count() for x in ONES)


def profiles(path, k):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == ROOTS[k], "wrong L1 premise", path)
    require(data[:7] == bytes((84, 49, 52, 1, N, k, GATES)), "header")
    tags = iter(data[7:])
    P = [set() for _ in range(GATES + 1)]
    P[GATES].add((0,) * (N-k) + (1,) * k)
    tally = [0, 0]

    def read(d, rows):
        tally[0] += 1
        for t in tags:
            if t in (0, 255):
                if t:
                    tally[1] += 1
                    P[d].add(tuple(sorted(counts(rows))))
                return
            i, j = divmod(t, 16)
            require(0 <= i < j < N and d < GATES-1, "tree edge", t, d)
            read(d+1, step(rows, i, j))
        raise ValueError("truncated tree")

    read(0, LAYER[k])
    require(next(tags, None) is None and all(P), "trailing data or missing levels")
    print(f"U_{k}(12): explicit={tally[0]} live={tally[1]} profiles={sum(map(len, P))}")
    return P


def relabel(rows, order):
    # order[new] = old. Apply transpositions to the complete row set.
    here = list(range(N))
    p = [0] * N
    for i, old in enumerate(order):
        p[old] = i
        if here[i] != old:
            j = here.index(old, i+1)
            here[i], here[j] = here[j], here[i]
            x, y = rows & BAD[i, j], rows & BAD[j, i]
            s = SHIFT[i, j]
            rows = (rows ^ x ^ y) | (x << s) | (y >> s)
    return rows, tuple(p)


def check_five(P):
    """Track only raw inputs, one-step low groups and single-gate exits."""
    visits = Counter()

    @cache
    def explore(d, rows, tag, short):
        visits[d] += 1
        require(sum(visits.values()) <= 50000, "state limit (five)")
        if d == GATES:
            require(rows.bit_count() == 1 and "r" not in tag, "unfinished")
            return frozenset([short])
        possible = set()
        for i, j in PAIRS:
            if not (rows & BAD[i, j] and rows & BAD[j, i]):
                continue
            a, b = tag[i], tag[j]
            mixed = bool(rows & ONES[i] & ONES[j])
            if "l" in (a, b) and mixed:
                continue
            y = step(rows, i, j)
            c = counts(y)
            if tuple(sorted(c)) not in P[d+1]:
                continue
            t = list(tag)
            raw = (a == "r") + (b == "r")
            t[i], t[j] = ("l" if raw and mixed else "."), "."
            order = sorted(range(N), key=lambda u: (c[u], t[u]))
            y, _ = relabel(y, order)
            possible.update(explore(d+1, y, "".join(t[u] for u in order),
                                    short + (0 if mixed else raw)))
        return frozenset(possible)

    short = explore(0, LAYER[5], "r" * N, 0)
    print(f"5: states={sum(visits.values())} one-gate counts at low cap 2={sorted(short)}")
    require(short == {0}, "short-side criterion", short)


def live_six(P):
    """Build a labelled all-optimum prefix graph from L1 profile coverage."""
    adj = [{}]  # vertex 0 is the final, single-row image
    work = Counter()

    @cache
    def visit(d, rows):
        work[d] += 1
        require(sum(work.values()) <= 50000, "state limit (six)")
        if d == GATES:
            require(rows.bit_count() == 1, "six: final image")
            return 0
        edges = {}
        for i, j in PAIRS:
            if not (rows & BAD[i, j] and rows & BAD[j, i]):
                continue
            y = step(rows, i, j)
            c = counts(y)
            if tuple(sorted(c)) not in P[d+1]:
                continue
            order = sorted(range(N), key=c.__getitem__)
            w, p = relabel(y, order)
            v = visit(d+1, w)
            if v is not None:
                edges[i, j] = v, p, bool(y & ONES[i])
        if not edges:
            return None
        adj.append(edges)
        return len(adj)-1

    root = visit(0, LAYER[6])
    require(root and root == len(adj)-1 and len(adj[root]) == len(PAIRS), "missing root")
    print(f"6: states={sum(work.values())} vertices={len(adj)} edges={sum(map(len, adj))}")
    return adj


def local_types(adj):
    # r = raw. l,h = direct low/high source outputs, with the same guess:
    # uppercase iff the source is long. Check the guess at the next low touch.
    # t = one low token from a non-source. Dot = no data.
    work = Counter()

    @cache
    def walk(u, tag):
        work[u] += 1
        require(walk.cache_info().misses <= 250000, "type limit")
        if not u:
            require(all(z == "." for z in tag), "unconsumed tags", tag)
            return frozenset([(0, 0, 0)])
        answer = set()
        for (i, j), (v, p, mixed) in adj[u].items():
            a, b = tag[i], tag[j]
            if (a == "r" and b in "lLhH") or (b == "r" and a in "lLhH"):
                # Overlap is also checked separately at the graph root.
                raise ValueError("overlap in live prefix graph")
            if any(x in "lL" and (x == "L") != mixed for x in (a, b)):
                continue
            hh = a in "hH" and b in "hH"
            short = ((a == "h") + (b == "h")) if hh else 0
            long_inputs = (2 * ((a == "L") + (b == "L"))
                           + int(a == "t" and mixed) + int(b == "t" and mixed))
            if a == b == "r":
                choices = ("LH", "lh")
            else:
                choices = ("t." if mixed and "r" in (a, b) else "..",)
            t = [None] * N
            for s, dest in enumerate(p):
                t[dest] = tag[s]
            for low_tag, high_tag in choices:
                t[p[i]], t[p[j]] = low_tag, high_tag
                for count, pairs, exceptions in walk(v, "".join(t)):
                    answer.add((count + long_inputs, pairs + int(hh), exceptions + short))
        return frozenset(answer)

    root = len(adj)-1
    v, p, _ = adj[root][0, 1]
    require(all(tuple(sorted((p[i], p[j]))) not in adj[v]
                for i in (0, 1) for j in range(2, N)), "root overlap")
    values = walk(root, "r" * N)
    require(values, "empty type set")
    print(f"6: labelled states={sum(work.values())}, (long inputs, HH, short sources)={sorted(values)}")
    require(all(c >= 6 and b <= 1 and h > b for c, h, b in values),
            "local hypotheses", values)


def common_suffix(adj):
    """Two source choices followed by identical physical gates."""
    # p,q transport old positions to the two next local numberings.
    # If the physical orientation is reversed in the second numbering,
    # swap the two names in the transported correspondence.
    work = Counter()

    def advance(v, t, a, b, w, p):
        i, j = t[a], t[b]
        other = adj[v].get((min(i, j), max(i, j)))
        if other is None:
            return None
        z, q, _ = other
        moved = [None] * N
        for h in range(N):
            moved[p[h]] = q[t[h]]
        if i > j:
            moved[p[a]], moved[p[b]] = moved[p[b]], moved[p[a]]
        return w, z, tuple(moved)

    @cache
    def compatible(u, v, t):
        work["product"] += 1
        require(work["product"] <= 200000, "product limit")
        if not u or not v:
            require(u == v == 0, "unequal depths")
            return True
        for (a, b), (w, p, _) in adj[u].items():
            nxt = advance(v, t, a, b, w, p)
            if nxt is not None and compatible(*nxt):
                return True
        return False

    # Before the first use of either candidate partner, the images are
    # copies under their transposition. No condition on the final targets.
    @cache
    def first(u, b, c):
        work["before"] += 1
        require(work["before"] <= 200000, "initial product limit")
        if not u:
            return True
        for (i, j), (v, p, _) in adj[u].items():
            if b in (i, j) or c in (i, j):
                continue
            if first(v, p[b], p[c]):
                return True
        # Check one step touching b or c, then use general transport.
        t = list(range(N))
        t[b], t[c] = c, b
        for (a, d), (v, p, _) in adj[u].items():
            if b not in (a, d) and c not in (a, d):
                continue
            nxt = advance(u, t, a, d, v, p)
            if nxt is None:
                continue
            work["split"] += 1
            if compatible(*nxt):
                return True
        return False

    v, p, _ = adj[-1][0, 1]
    require(not first(v, p[1], p[2]), "possible replacement")
    print("6: common suffix impossible", dict(work))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--trees", type=Path, default=DEFAULT, help="directory with the L1 T14 trees")
    ap.add_argument("--part", choices=("five", "six", "all"), default="all")
    args = ap.parse_args()
    if args.part != "five":
        graph = live_six(profiles(args.trees / "u12_6.tree", 6))
        local_types(graph)
        common_suffix(graph)
    if args.part != "six":
        check_five(profiles(args.trees / "u12_5.tree", 5))
    print(f"PASS four-step smaller-task checks ({args.part})")


if __name__ == "__main__":
    main()
