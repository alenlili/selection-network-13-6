"""Implicit exact classification with zero-based rank and unrank on a live graph."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from itertools import permutations
from math import factorial, gcd
from pathlib import Path
import sys

from burnside import (Graph, CounterIE, multiplicity, pair, partitions, permutation,
                      product_coeff, report)
from circuits import canonical, decode, divide, gate_text, read_gates, require, select


@dataclass(frozen=True)
class Prefix:
    node: int
    ports: tuple       # in the current node's coordinates, 0 = untouched input
    previous: int      # ports strictly larger belong to last layer
    group: tuple       # automorphism action on used active ports; free inputs separate
    code: tuple


def port_sigma(n, assigned, cycles, free):
    """Augment a permutation of known ports by one representative on the fresh set."""
    out = list(assigned)
    for i, q in enumerate(permutation(cycles)):
        out[free[i]] = free[q]
    return tuple(out)


def base(g, d, build_group=True):
    """Fix a size-d matching with disjoint consecutive input pairs."""
    u, ix, ports = g.root, g.id, [0] * g.n
    for i in range(d):
        edge = g.edges[u].get(pair(ix[2*i], ix[2*i+1]))
        if edge is None:
            return None
        v, a, b, p = edge
        ports[a], ports[b] = 2*i+1, 2*i+2
        moved = [0] * g.n
        for q in g.id:
            moved[p[q]] = ports[q]
        ports, ix, u = moved, tuple(p[z] for z in ix), v
    group = ()
    if build_group:
        group = tuple(sorted({initial_action(g, u, ports, p)
                              for p in permutations(range(d))}))
    return Prefix(u, tuple(ports), 0, group, (((0, 0),)*d,))


def initial_action(g, u, ports, action):
    out = list(g.id)
    for a in g.active[u]:
        if ports[a]:
            i, t = divmod(ports[a]-1, 2)
            out[a] = ports.index(2*action[i]+t+1)
    return tuple(out)


def grouped(counter, *, twos=False):
    """Burnside by the stabilizer of a *marked* matching, no root matching loop."""
    g = counter.g
    require(not twos or gcd(g.n, g.k, g.m) == 1, "2-group shortcut not applicable")
    mass, named = [0] * (g.n//2+1), [0] * (g.n//2+1)
    for j in range(1, g.n//2+1):
        s = base(g, j, False)
        if not s:
            break
        f = g.n-2*j
        free = tuple(a for a in g.id if s.ports[a] == 0)
        markings = divide(factorial(g.n), (factorial(j)*factorial(f)) << j)
        for degree, coeff in enumerate(product_coeff((1,)*j)):
            named[degree] += coeff*markings*counter.fixed(s.node, g.id)
        for a in partitions(j, twos=twos):
            act = initial_action(g, s.node, s.ports, permutation(a))
            total = 0
            for b in partitions(f, twos=twos):
                sigma = port_sigma(g.n, act, b, free)
                total += multiplicity(b)*counter.fixed(s.node, sigma)
            mult = (markings << j)*multiplicity(a)*total
            for degree, coeff in enumerate(product_coeff(a)):
                mass[degree] += coeff*mult
    require(min(mass[1:]) >= 0 and min(named[1:]) >= 0, "first distribution")
    return [divide(x, factorial(g.n)) for x in mass[1:]], named[1:]


def children(g, s):
    """Canonical augmentation by a full layer. Order = lex of sorted port pairs."""
    u, ports, start = s.node, s.ports, s.previous
    eligible = sorted({pair(ports[a], ports[b]) for a, b in g.edges[u]
                       if max(ports[a], ports[b]) > start})
    coords = {t: i for i, t in enumerate(ports) if t}
    free = [i for i, t in enumerate(ports) if not t]
    offset = max(ports)

    def visit(index, used, fresh, node, ix, row, rays):
        for j in range(index, len(eligible)):
            x, y = eligible[j]
            if x in used or y in used or (not x and fresh == len(free)):
                continue
            a, b = coords[x] if x else free[fresh], coords[y]
            info = g.edges[node].get(pair(ix[a], ix[b]))
            if info is None:
                continue
            v, lo, hi, p = info
            newix = tuple(p[z] for z in ix)
            arc = (a, b) if ix[a] == lo else (b, a)
            ext = rays + (arc,)
            key = row + ((x, y),)
            stabilizers = []
            for sig in s.group:
                target = tuple(pair(ports[sig[l]], ports[sig[h]]) for l, h in ext)
                moved = tuple(sorted(target))
                if moved < key:
                    break  # future sorted additions cannot repair this violation
                if moved == key:
                    stabilizers.append((sig, target))
            else:
                dest = [0] * g.n
                for z in g.id:
                    dest[newix[z]] = ports[z]
                by_key = dict(zip(key, ext))
                for i, (l, h) in enumerate(ext):
                    dest[newix[l]], dest[newix[h]] = offset+2*i+1, offset+2*i+2
                induced = set()
                for sig, target in stabilizers:
                    tau = list(g.id)
                    for z in g.id:
                        tau[newix[z]] = newix[sig[z]]
                    for (l, h), moved in zip(ext, target):
                        L, H = by_key[moved]
                        tau[newix[l]], tau[newix[h]] = newix[L], newix[H]
                    for z in g.id:
                        if z not in g.active[v]:
                            tau[z] = z
                    require(sorted(tau) == list(g.id), "not a permutation")
                    induced.add(tuple(tau))
                require(induced, "missing identity")
                yield Prefix(v, tuple(dest), offset, tuple(sorted(induced)), s.code+(key,))
                yield from visit(j+1, used | ({x, y} - {0}), fresh + (not x),
                                 v, newix, key, ext)

    yield from visit(0, set(), 0, u, g.id, (), ())


def generate(g):
    """Stream all representatives with no Burnside computations."""
    def visit(s):
        if not g.edges[s.node]:
            yield s.code
        else:
            for child in children(g, s):
                yield from visit(child)

    for d in range(1, g.n//2+1):
        s = base(g, d)
        if s is None:
            break
        yield from visit(s)


class Index:
    def __init__(self, g, counter=None):
        self.g = g
        self.counter = counter or CounterIE(g)
        self.first, self.named = grouped(self.counter, twos=(gcd(g.n, g.k, g.m) == 1))
        self.total = sum(self.first)
        self.avoiding = cache(self._avoiding)

    def _avoiding(self, u, sigma, old):
        """No minimal suffix gate may use two ports outside the previous layer."""
        value = self.counter.fixed(u, sigma)
        for v, tau, parts in self.counter.transitions(u, sigma, within=old):
            qty = self.counter.fixed(v, tau)
            value += -qty if len(parts) % 2 else qty
        require(value >= 0, "exclusion negative")
        return value

    def count(self, s):
        g = self.g
        free = tuple(i for i in g.id if not s.ports[i])
        old = frozenset(i for i in g.active[s.node] if s.ports[i] <= s.previous)
        value = 0
        for p in s.group:
            for lengths in partitions(len(free)):
                sigma = port_sigma(g.n, p, lengths, free)
                value += multiplicity(lengths)*self.avoiding(s.node, sigma, old)
        return divide(value, len(s.group)*factorial(len(free)))

    def unrank(self, i):
        g = self.g
        require(0 <= i < self.total, "rank outside range")
        for d, qty in enumerate(self.first, 1):
            if i < qty:
                s = base(g, d)
                break
            i -= qty
        while g.edges[s.node]:
            for child in children(g, s):
                qty = self.count(child)
                if i < qty:
                    s = child
                    break
                i -= qty
            else:
                raise ValueError("child masses did not cover rank")
        require(i == 0, "terminal index")
        return s.code

    def rank(self, code):
        g = self.g
        d = len(code[0])
        require(1 <= d <= g.n//2, "bad first layer")
        result = sum(self.first[:d-1])
        s = base(g, d)
        require(s is not None and s.code[0] == code[0], "missing first layer")
        for row in code[1:]:
            for child in children(g, s):
                if child.code[-1] == row:
                    s = child
                    break
                result += self.count(child)
            else:
                raise ValueError("not a canonical member")
        require(not g.edges[s.node], "incomplete code")
        return result


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("graph", type=Path)
    arg.add_argument("--get", type=int, nargs="+", help="retrieve zero-based class numbers")
    arg.add_argument("--rank", type=Path, help="one network per line")
    arg.add_argument("--stream", type=int, help="emit at most this many gate lists")
    arg.add_argument("--images", action="store_true")
    args = arg.parse_args()
    g = Graph(args.graph)
    if args.images:
        g.check_images()
    if args.stream is not None:
        from itertools import islice
        for code in islice(generate(g), args.stream):
            print(gate_text(decode(g.n, code)))
        return
    obj = Index(g)
    report(g, obj.first, obj.named)
    if args.get:
        for i in args.get:
            code = obj.unrank(i)
            net = decode(g.n, code)
            select(g.n, g.k, net)
            require(canonical(g.n, net)[0] == code and obj.rank(code) == i, "round trip")
            print(i, gate_text(net))
    if args.rank:
        with args.rank.open(encoding="ascii") as stream:
            for line in stream:
                net = read_gates(line, g.n, g.m)
                select(g.n, g.k, net)
                code, aut = canonical(g.n, net)
                print(obj.rank(code), "aut", aut)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError) as err:
        sys.exit(f"error: {err}")
