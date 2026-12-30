"""First matching inclusion-exclusion on a complete graph of optimal continuations.

Nodes have fixed local coordinates. A row u v a b p0 ... p(n-1) means min to a,
max to b in u, then old i becomes p[i] in v. One edge per viable unordered pair.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, prod
from pathlib import Path
import sys
from circuits import divide, require


def pair(a, b):
    return (a, b) if a < b else (b, a)


class Graph:
    def __init__(self, path, *, keep_all=False):
        with path.open(encoding="ascii") as f:
            self.n, self.k, self.m, self.root = map(int, next(f).split())
            n = self.n
            require(1 <= self.k < n <= 14 and 1 <= self.m <= 40, "parameter range")
            self.id = tuple(range(n))
            self.edges = {}
            for i, s in enumerate(f, 2):
                u, v, a, b, *p = map(int, s.split())
                require(0 <= a < n and 0 <= b < n and a != b and u >= 0 and v >= 0,
                        f"edge {i}")
                require(sorted(p) == list(self.id), f"permutation {i}")
                row = self.edges.setdefault(u, {})
                require(pair(a, b) not in row, f"duplicate pair {i}")
                row[pair(a, b)] = (v, a, b, tuple(p))
                self.edges.setdefault(v, {})
        self.order, self.depth = [self.root], {self.root: 0}
        for u in self.order:
            depth, adj = self.depth[u], self.edges[u]
            require((not adj) == (depth == self.m), f"wrong depth {u}")
            for v, _, _, _ in adj.values():
                if v not in self.depth:
                    self.order.append(v)
                    self.depth[v] = depth+1
                require(self.depth[v] == depth+1, f"level conflict {u}->{v}")
        require(len(self.edges) == len(self.depth), "unreachable nodes")
        # A still-variable wire need not be available for the *next* comparator.
        # Every completion eventually uses every variable wire and no fixed one.
        self.active = {}
        for u in reversed(self.order):
            if keep_all:
                self.active[u] = list(self.id)
                continue
            self.active[u] = []
            for v, a, b, p in self.edges[u].values():
                used = [i for i in self.id if i in (a, b) or p[i] in self.active[v]]
                require(not self.active[u] or self.active[u] == used, f"support {u}")
                self.active[u] = used

    def paths(self):
        counts = {}
        for u in reversed(self.order):
            adj = self.edges[u]
            counts[u] = sum(counts[v] for v, *_ in adj.values()) if adj else 1
        return counts[self.root]

    def check_images(self, prefix=()):
        """Check every given edge by exact image equality. No missing-edge claim."""
        images = {self.root: frozenset(x for x in range(1 << self.n)
                                       if x.bit_count() == self.k)}
        for a, b in prefix:
            x, y = 1 << a, 1 << b
            images[self.root] = frozenset(z ^ (x | y) if z & (x | y) == x else z
                                          for z in images[self.root])
        for u in self.order:
            old = images.pop(u)
            active = [j for j in self.id if len({x >> j & 1 for x in old}) == 2]
            require(active == self.active[u], f"active support {u}")
            for v, a, b, p in self.edges[u].values():
                bit_a, bit_b = 1 << a, 1 << b
                patterns = {x & (bit_a | bit_b) for x in old}
                require(bit_a in patterns and bit_b in patterns, f"inactive edge {u}")
                nxt = set()
                for z in old:
                    if z & bit_a and not z & bit_b:
                        z ^= bit_a | bit_b
                    nxt.add(sum(1 << p[j] for j in self.id if (z >> j) & 1))
                require(images.setdefault(v, nxt) == nxt, f"image {u}->{v}")


def partitions(n, largest=None, twos=False):
    if n == 0:
        yield ()
    else:
        for q in range(1, min(n, largest or n)+1):
            if twos and q & (q-1):
                continue
            for tail in partitions(n-q, q, twos):
                yield (q,) + tail


def permutation(lengths):
    ans = []
    for t in lengths:
        i = len(ans)
        ans.extend(range(i+1, i+t))
        ans.append(i)
    return tuple(ans)


def multiplicity(lengths):
    return divide(factorial(sum(lengths)), prod(j**c * factorial(c)
                                                for j, c in Counter(lengths).items()))


def edge_orbits(adj, sigma):
    """Orbit elements listed in action order. Omit internally nondisjoint orbits."""
    left = set(adj)
    result = []
    for first in adj:
        if first not in left:
            continue
        x, orbit, support = first, [], 0
        while x in left:
            left.remove(x)
            orbit.append(x)
            a, b = x
            support |= (1 << a) | (1 << b)
            x = pair(sigma[a], sigma[b])
        require(x == first, "input symmetry violated by graph")
        if support.bit_count() == 2*len(orbit):
            result.append((support, orbit))
    return result


def product_coeff(lengths):
    """Coefficients in ascending degree of product (X^length - 1)."""
    coeff = [1]
    for length in lengths:
        coeff = [a-b for a, b in zip([0]*length + coeff, coeff + [0]*length)]
    return coeff


class CounterIE:
    def __init__(self, graph):
        self.g = graph
        self.fixed = cache(self._fixed)
        self.markings = 0

    def transitions(self, u, sigma, within=None):
        """All nonempty invariant matchings. Keep old positions until a boundary."""
        g = self.g
        adj = g.edges[u]
        if within is not None:
            adj = {p: edge for p, edge in adj.items() if all(i in within for i in p)}
        blocks = edge_orbits(adj, sigma)

        def visit(i, used, node, index, action, lengths):
            for j in range(i, len(blocks)):
                mask, orbit = blocks[j]
                if used & mask:
                    continue
                seen = []
                v, ix = node, index
                rot = list(action)
                for x, y in orbit:
                    edge = g.edges[v].get(pair(ix[x], ix[y]))
                    if edge is None:
                        break
                    v, a, b, p = edge
                    seen.append((x, y) if ix[x] == a else (y, x))
                    ix = tuple(p[z] for z in ix)
                else:
                    for (a, b), (c, d) in zip(seen, seen[1:]+seen[:1]):
                        rot[a], rot[b] = c, d
                    tau = list(g.id)
                    active = g.active[v]
                    for z in g.id:
                        if ix[z] in active:
                            tau[ix[z]] = ix[rot[z]]
                    require(sorted(tau) == list(g.id), "active support not invariant")
                    parts = lengths + (len(orbit),)
                    self.markings += 1
                    yield v, tuple(tau), parts
                    yield from visit(j+1, used | mask, v, ix, rot, parts)

        yield from visit(0, 0, u, g.id, sigma, ())

    def _fixed(self, u, sigma):
        if not self.g.edges[u]:
            return 1
        ans = 0
        for v, tau, lengths in self.transitions(u, sigma):
            count = self.fixed(v, tau)
            ans += count if len(lengths) % 2 else -count
        require(ans >= 0, f"negative count at {u}")
        return ans

    def first(self, lengths):
        g = self.g
        poly = [0] * (g.n//2+1)
        for v, tau, parts in self.transitions(g.root, permutation(lengths)):
            value = self.fixed(v, tau)
            for j, c in enumerate(product_coeff(parts)):
                poly[j] += c * value
        # The empty marked set contributes the total to the constant term.
        require(sum(poly) == 0 and min(poly[1:]) >= 0, "invalid first distribution")
        return poly[1:]

    def count(self, *, twos=False, verbose=False):
        g = self.g
        require(not twos or gcd(g.n, g.k, g.m) == 1, "2-group shortcut not applicable")
        total = [0] * (g.n//2)
        identity = None
        for lengths in partitions(g.n, twos=twos):
            poly = self.first(lengths)
            if verbose:
                print("fixed", ".".join(map(str, lengths)), *poly)
            if len(lengths) == g.n:
                identity = poly
            mult = multiplicity(lengths)
            for j, x in enumerate(poly):
                total[j] += x * mult
        return [divide(x, factorial(g.n)) for x in total], identity


def report(g, C, named):
    P = g.paths()
    T = [divide(x << g.m, comb(g.n, g.k)) for x in named]
    if gcd(g.n, g.k, g.m) == 1:
        G = [divide(x << g.m, factorial(g.n)) for x in named]
    else:
        G = None
    W = divide(P << g.m, comb(g.n, g.k))
    print("n k m root nodes edges")
    edges = g.edge_count if hasattr(g, "edge_count") else sum(map(len, g.edges.values()))
    print(g.n, g.k, g.m, g.root, len(g.edges), edges)
    print("first C input_named G T")
    for j, (c, y) in enumerate(zip(C, named)):
        print(j+1, c, y, G[j] if G else "-", T[j])
    print(f"C={sum(C)} G={sum(G) if G else '-'} T={sum(T)} P={P} W={W}")


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("graph", type=Path)
    arg.add_argument("--images", action="store_true", help="check all given transitions")
    arg.add_argument("--twos", action="store_true", help="omit cycles not powers of two")
    arg.add_argument("--verbose", action="store_true", help="show all fixed counts")
    args = arg.parse_args()
    graph = Graph(args.graph)
    if args.images:
        graph.check_images()
    obj = CounterIE(graph)
    C, named = obj.count(twos=args.twos, verbose=args.verbose)
    report(graph, C, named)
    print("states", obj.fixed.cache_info().currsize, "markings", obj.markings)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError) as err:
        sys.exit(f"error: {err}")
