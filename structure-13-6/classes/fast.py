"""Compact C++ count engine with Python averaging, exact rank and unrank."""
from argparse import ArgumentParser
from functools import lru_cache
from math import factorial, gcd
from pathlib import Path
import subprocess
import sys

from burnside import pair, multiplicity, permutation, report
from circuits import canonical, decode, divide, gate_text, read_gates, require, select
from indexer import Index, generate

HERE = Path(__file__).resolve().parent


class Table:
    def __init__(self, parent, column, size):
        self.parent, self.column, self.size = parent, column, size

    def __getitem__(self, node):
        return self.parent.node(node)[self.column]

    def __len__(self):
        return self.size


class Engine:
    """A single local counter process. Cache graph rows lazily in the client."""
    def __init__(self, exe, graph):
        self.process = subprocess.Popen([str(exe.resolve()), str(graph.resolve())],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        text=True, encoding="ascii",
                                        creationflags=getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0))
        try:
            header = self.process.stdout.readline().split()
            require(len(header) == 7, "C++ graph read failed")
            self.n, self.k, self.m, self.root, nodes, self.edge_count, self.P = map(int, header)
        except BaseException:
            self.close()
            raise
        self.g = self
        self.edges = Table(self, 0, nodes)
        self.active = Table(self, 1, nodes)
        self.id = tuple(range(self.n))
        self.fixed = lru_cache(8192)(self.request)
        self.node = lru_cache(2048)(self._node)

    def paths(self):
        return self.P

    def query(self, *words):
        print(*words, file=self.process.stdin, flush=True)
        vals = self.process.stdout.readline().split()
        require(vals, "counter ended unexpectedly")
        return tuple(map(int, vals))

    def _node(self, u):
        mask, *edges = self.query("N", u)
        row = {}
        stride = 3+self.n
        for i in range(0, len(edges), stride):
            v, a, b = edges[i:i+3]
            row[pair(a, b)] = v, a, b, tuple(edges[i+3:i+stride])
        return row, tuple(i for i in self.id if mask >> i & 1)

    def request(self, u, sigma, forbidden=0, thread=False):
        value, = self.query("F", u, int(thread), forbidden, *sigma)
        return value

    def close(self):
        if self.process.poll() is None:
            try:
                print("Q", file=self.process.stdin, flush=True)
                self.process.wait(timeout=3)
            except (BrokenPipeError, subprocess.TimeoutExpired):
                self.process.kill()
                self.process.wait()
        self.process.stdin.close()
        self.process.stdout.close()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def physical(self):
        """Burnside on globally relabelled physical traces. Only semiregular actions."""
        total = 0
        divisor = gcd(self.n, self.k, self.m)
        for t in range(1, divisor+1):
            if divisor % t:
                continue
            lengths = (t,)*(self.n//t)
            count = self.fixed(self.root, permutation(lengths), 0, True)
            total += multiplicity(lengths)*count
        return divide(total, factorial(self.n))


class FastIndex(Index):
    def __init__(self, engine):
        super().__init__(engine, engine)
        self.avoiding = lru_cache(32768)(self._avoiding)

    def _avoiding(self, u, sigma, old):
        return self.counter.fixed(u, sigma, sum(1 << i for i in old))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--exe", type=Path, default=HERE / "run/counter.exe")
    parser.add_argument("--get", type=int, nargs="+")
    parser.add_argument("--rank", type=Path)
    parser.add_argument("--stream", type=int)
    parser.add_argument("--physical", action="store_true")
    args = parser.parse_args()
    with Engine(args.exe, args.graph) as g:
        if args.stream is not None:
            from itertools import islice
            for code in islice(generate(g), args.stream):
                print(gate_text(decode(g.n, code)))
            return
        obj = FastIndex(g)
        report(g, obj.first, obj.named)
        require(sum(obj.named) == g.fixed(g.root, g.id), "identity-polynomial mismatch")
        if args.physical:
            print("G", g.physical())
        if args.get:
            for i in args.get:
                code = obj.unrank(i)
                net = decode(g.n, code)
                select(g.n, g.k, net)
                require(canonical(g.n, net)[0] == code and obj.rank(code) == i, "round trip")
                print(i, gate_text(net))
        if args.rank:
            with args.rank.open(encoding="ascii") as f:
                for line in f:
                    net = read_gates(line, g.n, g.m)
                    select(g.n, g.k, net)
                    key, aut = canonical(g.n, net)
                    print(obj.rank(key), "aut", aut)
        print("identity_states action_states wide calls markings", *g.query("S"))


if __name__ == "__main__":
    try:
        main()
    except ValueError as err:
        sys.exit(f"error: {err}")
