"""Unmarked optimal circuits admitting a three-contact low or high chain.

Graph coordinates are fixed at the cut, with original 0,1,2,3 as star outputs.
Only input permutations on 4..12 act. Missing-edge coverage is a separate premise.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import factorial
from pathlib import Path
from argparse import ArgumentParser
from itertools import permutations
from burnside import (Graph, CounterIE, pair, permutation, multiplicity,
                      partitions, product_coeff)
from circuits import (require, divide, canonical, decode, gate_text, select,
                      read_gates, raw_layers)
from indexer import Prefix, Index, children, port_sigma
from catalogue import read
from fast import Engine, HERE

STAR = ((0, 1), (0, 2), (0, 3))
CUT = ((0, 0), (0, 1), (0, 3))
HIGH_STAR = ((0, 1), (1, 2), (2, 3))
HIGH_CUT = ((0, 0), (0, 2), (0, 4))
DEFAULT = HERE.parent / "chains/low.graph"


def anchor(g, j):
    """Fix j more source gates on the nine fresh inputs."""
    high = getattr(g, "high", False)
    u, ix, ports = g.root, g.id, ([1, 3, 5, 6] if high else [5, 2, 4, 6]) + [0]*9
    for r in range(j):
        edge = g.edges[u].get(pair(ix[4+2*r], ix[5+2*r]))
        if edge is None:
            return None
        v, a, b, p = edge
        ports[a], ports[b] = 7+2*r, 8+2*r
        nxt = [0]*13
        for i in g.id:
            nxt[p[i]] = ports[i]
        u, ix, ports = v, tuple(p[z] for z in ix), nxt
    group = []
    for perm in permutations(range(j)):
        sigma = list(g.id)
        for h in range(j):
            for q in (7, 8):
                sigma[ports.index(q+2*h)] = ports.index(q+2*perm[h])
        group.append(tuple(sigma))
    prefix = HIGH_CUT if high else CUT
    return Prefix(u, tuple(ports), 0, tuple(group), (prefix + ((0, 0),)*j,))


def direct(c, *, verbose=False):
    g = c.g
    require((g.n, g.k, g.m) == (13, 6, 27), "anchored parameters")
    u, ix, x = g.root, g.id, 4
    for y in (5, 6, 7):
        e = g.edges[u].get(pair(x, ix[y]))
        if not e:
            break
        u, a, b, p = e
        x = p[b if getattr(g, "high", False) else a]
        ix = tuple(p[z] for z in ix)
    else:
        raise ValueError("second disjoint chain")
    qty = 0
    for lengths in partitions(9):
        sigma = tuple(range(4))+tuple(4+j for j in permutation(lengths))
        value = c.fixed(g.root, sigma)
        qty += multiplicity(lengths)*value
        if verbose and value:
            print("fixed", ".".join(map(str, lengths)), value)
    return divide(qty, factorial(9))


class StarIndex(Index):
    def __init__(self, g, counter=None):
        self.g = g
        self.counter = counter or CounterIE(g)
        self.avoiding = lru_cache(8192)(self._avoiding)
        self.first = [0]*5
        self.named = [0]*5
        for j in range(5):
            s = anchor(g, j)
            if not s:
                break
            # Orbits with a marked unordered j-set of additional sources.
            f = 9-2*j
            free = tuple(i for i in g.id if not s.ports[i])
            marks = divide(factorial(9), (factorial(j)*factorial(f)) << j)
            factor = self.counter.fixed(s.node, g.id)
            for q, coef in enumerate(product_coeff((1,)*j)):
                self.named[q] += marks*factor*coef
            for a in partitions(j):
                sigma = list(g.id)
                for i, x in enumerate(permutation(a)):
                    for off in (7, 8):
                        sigma[s.ports.index(off+2*i)] = s.ports.index(off+2*x)
                val = 0
                for b in partitions(f):
                    tau = port_sigma(g.n, sigma, b, free)
                    val += multiplicity(b)*self.counter.fixed(s.node, tau)
                weight = (marks << j)*multiplicity(a)*val
                for q, coef in enumerate(product_coeff(a)):
                    self.first[q] += weight*coef
        self.first = [divide(x, factorial(9)) for x in self.first]
        self.total = sum(self.first)
        require(min(self.first+self.named) >= 0, "negative count")
        require(self.total == direct(self.counter), "direct Burnside mismatch")
        require(sum(self.named) == self.counter.fixed(g.root, g.id), "identity mismatch")

    def _avoiding(self, u, sigma, old):
        if isinstance(self.counter, Engine):
            return self.counter.fixed(u, sigma, sum(1 << i for i in old))
        return super()._avoiding(u, sigma, old)

    def unrank(self, i):
        require(0 <= i < self.total, "rank")
        for j, v in enumerate(self.first):
            if i < v:
                s = anchor(self.g, j)
                break
            i -= v
        while self.g.edges[s.node]:
            for child in children(self.g, s):
                val = self.count(child)
                if i < val:
                    s = child
                    break
                i -= val
            else:
                raise ValueError("branch mass")
        require(i == 0, "terminal")
        return s.code

    def rank(self, code):
        j = len(code[0])-3
        s = anchor(self.g, j)
        require(s is not None and s.code[0] == code[0], "wrong anchored prefix")
        value = sum(self.first[:j])
        for row in code[1:]:
            for child in children(self.g, s):
                if child.code[-1] == row:
                    s = child
                    break
                value += self.count(child)
            else:
                raise ValueError("not a canonical anchored code")
        require(not self.g.edges[s.node], "incomplete")
        return value


def anchored_code(net, high=False):
    """Locate the unique star and move it and all other sources to the front."""
    n = 13
    groups = raw_layers(n, net)
    succ = {}
    for group in groups:
        for a, b, j in group:
            if not a or not b:
                succ[max(a, b)] = j
    chains = []
    pin = 2 if high else 1
    for _, _, i in groups[0]:
        j = succ.get(2*i+pin)
        if j is not None and (2*j+pin) in succ:
            chains.append((i, j, succ[2*j+pin]))
    require(len(chains) == 1, "not a unique star")
    chain = chains[0]
    sources = tuple(i for _, _, i in groups[0] if i != chain[0])
    consumed = set(chain+sources)
    best = None
    for order in permutations(sources):
        ports = [0]*n
        for j, i in enumerate(chain+order):
            a, b = net[i]
            ports[a], ports[b] = 2*j+1, 2*j+2
        key = [(HIGH_CUT if high else CUT)+((0, 0),)*len(order)]
        remaining = [j for j in range(len(net)) if j not in consumed]
        t = len(consumed)
        while remaining:
            seen, todo, layer = set(), [], []
            for j in remaining:
                a, b = net[j]
                if a in seen or b in seen:
                    todo.append(j)
                else:
                    layer.append((pair(ports[a], ports[b]), a, b))
                seen.update((a, b))
            layer.sort()
            key.append(tuple(item[0] for item in layer))
            for _, a, b in layer:
                ports[a], ports[b] = 2*t+1, 2*t+2
                t += 1
            remaining = todo
        if best is None or tuple(key) < best:
            best = tuple(key)
    return best


def audit(obj, path, packed=None):
    lines = path.read_text(encoding="ascii").splitlines()
    require(lines[-1].startswith("COMPLETE C "), "truncated catalogue")
    first, named, aut, depths, shape = (Counter() for _ in range(5))
    mass = 0
    for row in lines[2:-1]:
        d, lo, hi, cross, fresh, both, h, a, qty, lin = map(int, row.split())
        first[d] += qty
        factor = divide(factorial(9), a << (d-1))
        named[d] += factor*qty
        aut[a] += qty
        depths[h] += qty
        shape[d, lo, hi, cross, fresh, both] += qty
        mass += factor*lin
    require([first[i+1] for i in range(5)] == obj.first, "first discrepancy")
    require([named[i+1] for i in range(5)] == obj.named, "named discrepancy")
    require(mass == obj.g.paths(), "suffix linear-extension mass")
    print("anchored mass", mass, "aut", sorted(aut.items()))
    print("depths", sorted(depths.items()))
    print("d low high cross fresh double C")
    for key, qty in sorted(shape.items()):
        print(*key, qty)
    if packed:
        require(packed.stat().st_size == 30*obj.total, "packed size")
        print("packed", sha256(packed.read_bytes()).hexdigest())
        tests = {0, obj.total-1, obj.total//2, obj.total//4, obj.total//3}
        for j in range(1, 5):
            t = sum(obj.first[:j])
            if 0 < t < obj.total:
                tests.update((t-1, t))
        for i in sorted(tests):
            net = read(packed, 30, i)
            require(net[:3] == STAR, "prefix")
            select(13, 6, net)
            key = anchored_code(net)
            require(obj.rank(key) == i and obj.unrank(i) == key, "index")
            full, a = canonical(13, net)
            require(anchored_code(decode(13, full)) == key, "reordered index")
        print("ranks", *sorted(tests))


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("graph", nargs="?", type=Path)
    arg.add_argument("--high", action="store_true")
    arg.add_argument("--fast", action="store_true")
    arg.add_argument("--images", action="store_true")
    arg.add_argument("--get", nargs="+", type=int)
    arg.add_argument("--rank", type=Path, help="one oriented network per line")
    arg.add_argument("--stats", type=Path)
    arg.add_argument("--packed", type=Path)
    cfg = arg.parse_args()
    if cfg.graph is None:
        cfg.graph = DEFAULT.with_name("high.graph") if cfg.high else DEFAULT
    require(not cfg.high or cfg.stats is None, "packed audit targets low stars")
    g = Graph(cfg.graph)
    g.high = cfg.high
    print("graph", sha256(cfg.graph.read_bytes()).hexdigest(), len(g.order),
          sum(map(len, g.edges.values())), "P", g.paths())
    if cfg.images:
        g.check_images(HIGH_STAR if cfg.high else STAR)
        print("all given edges verified from anchored image")
    engine = Engine(HERE / ("run/counter.exe" if __import__("sys").platform=="win32" else "run/counter"), cfg.graph) if cfg.fast else None
    if engine:
        engine.high = cfg.high
    try:
        obj = StarIndex(g, engine)
        direct(obj.counter, verbose=True)
        print("C", obj.total, "first", obj.first, "named", obj.named)
        for j in range(5):
            s = anchor(g, j)
            require((obj.count(s) if s else 0) == obj.first[j], "first exclusion")
        if cfg.get:
            for i in cfg.get:
                key = obj.unrank(i)
                net = decode(13, key)
                select(13, 6, net)
                require(anchored_code(net, cfg.high) == key and obj.rank(key) == i, "index")
                print(i, gate_text(net))
        if cfg.rank:
            with cfg.rank.open(encoding="ascii") as f:
                for line in f:
                    net = read_gates(line, 13, 30)
                    select(13, 6, net)
                    key = anchored_code(net, cfg.high)
                    i = obj.rank(key)
                    require(obj.unrank(i) == key, "reverse index")
                    print(i, "aut", canonical(13, net)[1])
        if cfg.stats:
            audit(obj, cfg.stats, cfg.packed)
    finally:
        if engine:
            engine.close()


if __name__ == "__main__":
    main()
