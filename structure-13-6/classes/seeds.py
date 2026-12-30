"""Zero-based rank and unrank for active 8-wire bases used by the insertion code.

Load one graph per (k, m) and reuse SeedIndex for queries. No global files
are created. The numeric order is intrinsic to the canonical port code.
"""
from argparse import ArgumentParser
from contextlib import contextmanager
from pathlib import Path
import json
import sys
from burnside import Graph
from circuits import canonical, decode, gate_text, read_gates, require, select
from fast import Engine, FastIndex
from indexer import Index

HERE = Path(__file__).resolve().parent
# Joint address convention for the eight tagged catalogues in handoff/EIGHT.md.
# Only the optional joint/local conversion uses the recorded counts. The index
# itself and eight_audit.py compute all counts directly from the graphs.
SIZES = {(3, 13): 66214, (3, 14): 30890017, (3, 15): 2478641575,
         (4, 14): 1333686, (4, 15): 543070031,
         (5, 13): 66214, (5, 14): 30890017, (5, 15): 2478641575}
CASES = tuple(sorted(SIZES))
DEFAULT = HERE.parent / "insertion/run"


def joint(k, m, number):
    """A single 33-bit address for the tagged 8-wire class."""
    require((k, m) in SIZES and type(number) is int and 0 <= number < SIZES[k, m],
            "invalid local address")
    return number + sum(SIZES[t] for t in CASES if t < (k, m))


def local(number):
    """Invert the joint address without creating an index or reading a graph."""
    require(type(number) is int and 0 <= number < sum(SIZES.values()), "invalid address")
    for k, m in CASES:
        if number < SIZES[k, m]:
            return k, m, number
        number -= SIZES[k, m]
    raise ArithmeticError("size table")


def source(folder, k, m):
    for file in (folder/f"e{k}-{m}.graph", folder/f"k{k}{m}.graph"):
        if file.is_file():
            return file
    if k == 5:
        return source(folder, 3, m)
    raise FileNotFoundError(f"no graph for (8,{k},{m}) at {folder}")


def base_graph(k, m, folder=DEFAULT):
    require((k, m) in CASES, "not an active eight-wire base problem")
    g = Graph(source(Path(folder), k, m))
    require(g.n == 8 and g.m == m, "wrong graph dimensions")
    if g.k == 3 and k == 5:
        # Complement the rows and reverse every comparison. Old-to-new
        # coordinate changes and the live support are unchanged.
        for row in g.edges.values():
            for p, (v, a, b, perm) in row.items():
                row[p] = (v, b, a, perm)
        g.k = k
    require(g.k == k, "wrong weight")
    return g


class SeedIndex:
    def __init__(self, k, m, folder=DEFAULT, *, verify=False, _engine=None):
        self.k, self.m = k, m
        if _engine is None:
            self.g = base_graph(k, m, folder)
            if verify:
                self.g.check_images()
            self.index = Index(self.g)
        else:
            self.g = _engine
            self.index = FastIndex(self.g)
        self.total = self.index.total

    def get(self, number):
        require(type(number) is int, "rank must be an integer")
        return decode(8, self.index.unrank(number))

    def rank(self, net):
        require(len(net) == self.m, "length")
        require(all(0 <= i < 8 and 0 <= j < 8 and i != j for i, j in net), "bad endpoint")
        select(8, self.k, net)
        code, _ = canonical(8, net)
        return self.index.rank(code)

    def pack(self, code):
        """Replace a canonical eight-input leaf in insertion.codec.encode by its index."""
        n, k, raw, steps = code
        require(n == 8 and k == self.k, "base mismatch")
        net = read_gates(raw, 8, self.m)
        number = self.rank(net)
        require(self.get(number) == net and raw == gate_text(net), "not canonical")
        return 8, k, self.m, number, steps

    def unpack(self, packed):
        n, k, m, number, steps = packed
        require((n, k, m) == (8, self.k, self.m), "index mismatch")
        return 8, k, gate_text(self.get(number)), steps


class SeedEngine(Engine):
    """Complement commutes with port permutations and forbidden-set action.

    Only the row query changes on a dual graph. The engine's fixed-point
    counts are unchanged pointwise, including the off-root queries.
    """
    def _node(self, u):
        row, active = super()._node(u)
        if self.dual:
            row = {p: (v, b, a, q) for p, (v, a, b, q) in row.items()}
        return row, active


@contextmanager
def fast_seed(k, m, folder=DEFAULT, *, verify=False, exe=HERE/"run/counter.exe"):
    require((k, m) in CASES, "not an active eight-wire base problem")
    if verify:
        base_graph(k, m, folder).check_images()
    with SeedEngine(Path(exe), source(Path(folder), k, m)) as e:
        e.dual = e.k == 3 and k == 5
        if e.dual:
            e.k = 5
        require((e.n, e.k, e.m) == (8, k, m), "wrong graph")
        yield SeedIndex(k, m, _engine=e)


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("k", type=int)
    arg.add_argument("m", type=int)
    arg.add_argument("--folder", type=Path, default=DEFAULT)
    arg.add_argument("--images", action="store_true")
    arg.add_argument("--fast", action="store_true")
    mode = arg.add_mutually_exclusive_group()
    mode.add_argument("--get", type=int, nargs="+")
    mode.add_argument("--rank", type=Path)
    mode.add_argument("--pack", action="store_true", help="JSONL stdin, insertion-code leaf only")
    mode.add_argument("--unpack", action="store_true", help="JSONL stdin, insertion-code leaf only")
    args = arg.parse_args()
    if args.fast:
        with fast_seed(args.k, args.m, args.folder, verify=args.images) as db:
            run(db, args)
    else:
        run(SeedIndex(args.k, args.m, args.folder, verify=args.images), args)


def run(db, args):
    if args.get:
        for j in args.get:
            print(gate_text(db.get(j)))
    elif args.rank:
        with args.rank.open(encoding="ascii") as f:
            for s in f:
                print(db.rank(read_gates(s, 8, args.m)))
    elif args.pack or args.unpack:
        conv = db.pack if args.pack else db.unpack
        for line in sys.stdin:
            print(json.dumps(conv(json.loads(line)), separators=(",", ":")))
    else:
        print("8", args.k, args.m, "C", db.total, "first", *db.index.first)


if __name__ == "__main__":
    main()
