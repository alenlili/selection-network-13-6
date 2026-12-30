"""Replay mass checks on the streaming catalogue and decode packed representatives."""
from argparse import ArgumentParser
from collections import Counter
from math import factorial
from pathlib import Path
from circuits import canonical, decode, divide, gate_text, require, select
from indexer import Index
from burnside import Graph


def read(path, m, i):
    require(i >= 0, "negative index")
    with path.open("rb") as f:
        f.seek(i*m)
        raw = f.read(m)
    require(len(raw) == m, "end of file")
    return tuple(divmod(z, 16) for z in raw)


def audit(path, packed=None, graph=None):
    lines = path.read_text(encoding="ascii").splitlines()
    n, k, m, root, nodes, edges, expected = map(int, lines[0].split())
    require(lines[1] == "d low high cross fresh double depth aut C sum_L", "header")
    end = lines[-1].split()
    require(end[:2] == ["COMPLETE", "C"], "truncated or limited run")
    second, aut, depth, first, named = [Counter() for _ in range(5)]
    mass = 0
    for s in lines[2:-1]:
        d, lo, hi, mixed, fresh, both, h, a, qty, lin = map(int, s.split())
        second[d, lo, hi, mixed, fresh, both] += qty
        first[d] += qty
        depth[h] += qty
        aut[a] += qty
        y = divide(factorial(n), a << d)
        named[d] += y*qty
        mass += y*lin
    count = sum(first.values())
    require(count == int(end[2]), "class total")
    require(mass == expected, "linear-extension mass mismatch")
    print("C", count, "P", mass, "named", sum(named.values()))
    print("first", sorted(first.items()))
    print("depth", sorted(depth.items()))
    print("aut", sorted(aut.items()))
    print("d low high cross fresh double classes")
    for key, value in sorted(second.items()):
        print(*key, value)
    if graph:
        g = Graph(graph)
        require((g.n, g.k, g.m, g.root) == (n, k, m, root), "parameters")
        obj = Index(g)
        require([first[j] for j in range(1, n//2+1)] == obj.first, "C distribution")
        require([named[j] for j in range(1, n//2+1)] == obj.named, "named distribution")
        if packed:
            require(packed.stat().st_size == count*m, "file size")
            tests = sorted({0, count-1, count//2, count//3, count//4}
                           | {sum(obj.first[:j])-1 for j in range(1, len(obj.first))
                              if sum(obj.first[:j])}
                           | {sum(obj.first[:j]) for j in range(1, len(obj.first))
                              if sum(obj.first[:j]) < count})
            for i in tests:
                net = read(packed, m, i)
                select(n, k, net)
                code, a = canonical(n, net)
                require(decode(n, code) == net and obj.rank(code) == i, "order mismatch")
                require(code == obj.unrank(i), "unrank mismatch")
            print("checked ranks", *tests)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("stats", type=Path)
    arg.add_argument("--packed", type=Path)
    arg.add_argument("--graph", type=Path)
    arg.add_argument("--get", nargs="+", type=int)
    args = arg.parse_args()
    if args.get:
        require(args.packed, "need packed file")
        m = int(args.stats.read_text(encoding="ascii").splitlines()[0].split()[2])
        for i in args.get:
            print(gate_text(read(args.packed, m, i)))
    else:
        audit(args.stats, args.packed, args.graph)
