"""Average fixed counts over all cycle types, compare arithmetic with a reference log."""
from pathlib import Path
from math import factorial, comb, prod, gcd
from collections import Counter
import sys
import re


def insist(cond, msg):
    if not cond:
        raise ValueError(msg)


def exact(a, b):
    q, r = divmod(a, b)
    insist(r == 0, (a, b))
    return q


def partitions(n, upper):
    if n == 0:
        yield ()
    for j in range(1, min(n, upper)+1):
        for before in partitions(n-j, j):
            yield before + (j,)


def read(path):
    lines = path.read_text("ascii").splitlines()
    n, k, m, nodes, edges = map(int, re.fullmatch(
        r"n=(\d+) k=(\d+) m=(\d+) nodes=(\d+) edges=(\d+)", lines[0]).groups())
    layer = [list(map(int, line.split())) for line in lines[2:m+3]]
    insist([v[0] for v in layer] == list(range(m+1)), "depths")
    insist(sum(v[1] for v in layer) == nodes and sum(v[2] for v in layer) == edges, "dimensions")
    paths = int(re.fullmatch(r"P=(\d+) time=.*", lines[m+3])[1])
    classes = [0]*5
    covered = set()
    for line in lines[m+4:-1]:
        tag, key, *data = line.split()
        shape = tuple(int(ch, 16) for ch in format(int(key), "x"))
        insist(tag == "TYPE" and len(data) == 10 and shape not in covered, "cycle type")
        covered.add(shape)
        part = prod(t**c*factorial(c) for t, c in Counter(shape).items())
        fixed = [(int(a) << 64)+int(b) for a, b in zip(data[::2], data[1::2])]
        if shape == (1,)*n:
            named = fixed
        if shape == (1,)*(n-2)+(2,):
            transposition = fixed
        for j, z in enumerate(fixed):
            classes[j] += z*exact(factorial(n), part)
    insist(covered == set(partitions(n, n)) and lines[-1].startswith("END "), "incomplete")
    insist([comb(n,2)*z for z in transposition] == [(j+1)*z for j,z in enumerate(named)], "transposition")
    classes = [exact(z, factorial(n)) for z in classes]
    T = [exact(z << m, comb(n, k)) for z in named]
    G = [exact(z << m, factorial(n)) for z in named] if gcd(gcd(n, k), m) == 1 else None
    W = exact(paths << m, comb(n, k))
    print(f"n={n} k={k} m={m} types={len(covered)} equal_cardinality_edges={sum(v[3] for v in layer)}")
    result = [f"{n} {k} {m} {nodes-1} {nodes} {edges}"]
    for i in range(5):
        result.append(f"{i+1} {classes[i]} {named[i]} {G[i] if G else '-'} {T[i]}")
    result.append(f"C={sum(classes)} G={sum(G) if G else '-'} T={sum(T)} P={paths} W={W}")
    return result, paths


if __name__ == "__main__":
    result, p = read(Path(sys.argv[1]))
    print("\n".join(result))
    if len(sys.argv) > 2:
        lines = Path(sys.argv[2]).read_text("ascii").splitlines()
        insist(result == [lines[1]]+lines[3:9], "reference discrepancy")
        print("Reference matches.")
    if len(sys.argv) > 3:
        lines = Path(sys.argv[3]).read_text("ascii").splitlines()
        target = "DONE "+" ".join(result[0].split()[:3])+f" P={p} "
        insist(sum(line.startswith(target) for line in lines) == 1, "coverage discrepancy")
        print("Independent path count matches.")
