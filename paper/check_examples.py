"""Direct finite checks for the gate tables in selection.tex (Python 3.10+).

This script checks the displayed examples. It performs no network search and
does not establish the computational lower bounds.
"""
import ast
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PAPER = (HERE / "selection.tex").read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def gates(name, n, length):
    blocks = re.findall(r"(?ms)^% BEGIN " + name + r"\s*(.*?)^% END " + name + r"$", PAPER)
    require(len(blocks) == 1, f"Missing or duplicate gate list {name}")
    pairs = [(int(i), int(j)) for i, j in re.findall(r"\((\d+),(\d+)\)", blocks[0])]
    require(len(pairs) == length and all(0 <= i < n and 0 <= j < n and i != j
                                        for i, j in pairs), f"Malformed {name}")
    return pairs


def step(x, i, j):
    return x + (1 << j) - (1 << i) if (x >> i & 1) and not (x >> j & 1) else x


def run(x, network):
    for i, j in network:
        x = step(x, i, j)
    return x


def layer(n, k):
    return {sum(1 << i for i in ones) for ones in combinations(range(n), k)}


def image(rows, network):
    return {run(x, network) for x in rows}


def failures(n, winner_mask, network):
    result = set()
    for x in range(1 << n):
        y = run(x, network)
        require(x.bit_count() == y.bit_count(), f"Weight changed at {x}")
        if (y & winner_mask).bit_count() != min(winner_mask.bit_count(), x.bit_count()):
            result.add(x)
    return result


def check_upper():
    for n, k, length, target, trace in [
        (12, 6, 26, 4032, [924, 238, 91, 39, 13, 2]),
        (13, 6, 30, 8064, [1716, 363, 137, 54, 24, 9, 1]),
        (14, 7, 33, 16256, [3432, 726, 270, 102, 52, 19, 4]),
    ]:
        p = gates(f"N{n}", n, length)
        rows = layer(n, k)
        counts = [len(rows)]
        for d, g in enumerate(p, 1):
            rows = {step(x, *g) for x in rows}
            if d % 5 == 0:
                counts.append(len(rows))
        require(counts == trace and rows == {target}, f"Trace on {n} wires")
        require(not failures(n, target, p), f"Incorrect upper witness at n={n}")
        print(n, "wires,", 1 << n, "binary inputs, layer counts", counts, "final", target)
    raw = (HERE / "top7_of_14_L33D9.txt").read_bytes()
    require(sha256(raw).hexdigest() ==
            "6130ffdfe156c2a66d77e492ae895456148505be2bb093982015e475f120a27a",
            "Expected the original SNpy bytes including the trailing space and LF")
    pairs = [tuple(map(int, t.split(":"))) for t in raw.decode().split()]
    require(gates("N14", 14, 33) == pairs, "Halver differs from SNpy")
    lean = (HERE / "ExactFourteen.lean").read_text(encoding="utf-8")
    for name, expected in [("witness", pairs), ("winners", list(range(7, 14)))]:
        blocks = re.findall(r"^def " + name + r" : [^\n]+? :=\s*(\[[^\]]*\])", lean, re.M)
        require(len(blocks) == 1 and ast.literal_eval(blocks[0]) == expected, name)


def check_overlap():
    head = [(0, 1), (0, 2)]
    ordinary = layer(11, 6)
    extra = {x for x in layer(11, 5) if (x & 3) == 3}
    base = layer(12, 6)
    split = {x << 1 for x in ordinary} | {1 + (x << 1) for x in extra}
    require(len(ordinary) == 462 and len(extra) == 84 and image(base, head) == split,
            "Overlap image")
    pre = gates("P", 11, 13)
    post = gates("R", 11, 10)
    require(pre[-1] == (9, 5) and image(ordinary, pre + post) == {63}, "Ordinary tests")
    good = {47, 79, 143, 173, 174, 1039, 1069, 1070, 1165, 1166}
    require(image(extra - {31}, pre) == good, "Intermediate extra codes")
    for y in extra:
        z = run(y, pre)
        require(z >> 9 & 1 == 0, f"Invalid zero condition at {y}")
        out = run(z | 512, post)
        require(out == (543 if y == 31 else 63), f"Extra row {y}")
        require(step(out, 9, 5) == 63, "Marked repair")
    require(step(63, 9, 5) == 63, "Ordinary repair")
    lift = lambda p: [(i + 1, j + 1) for i, j in p]
    near = head + lift(pre) + [(0, 10)] + lift(post)
    require(len(near) == 26 and failures(12, 126, near) == {63}, "Single failure")
    require(not failures(12, 126, near + [(10, 6)]), "Twelve-wire repair")
    # The transported cases follow by symmetry. Check the orbit explicitly.
    orbit = {7 + sum(1 << i for i in triple) for triple in combinations(range(3, 12), 3)}
    require(orbit == {1 + 2*y for y in extra}, "Orbit on the nine free wires")
    require({x for x in base if run(x, head) in orbit} == orbit, "Unique preimages")
    # Image equality after (0,1)(0,2)(1,3), interchanging wires 1 and 2.
    def swap12(x):
        return x ^ 6 if (x & 6) in (2, 4) else x
    left = {swap12(x) for x in image(base, head + [(1, 3)])}
    right = image(base, [(0, 1), (2, 3), (0, 3)])
    require(left == right, "Three-gate image equality")
    # Each of the three remaining symmetry classes is nonempty.
    pairs = set(combinations(range(12), 2))
    useful = {(i, j) for i, j in pairs if
              {(x >> i & 1, x >> j & 1) for x in split} >= {(0, 1), (1, 0)}}
    require(pairs - useful == {(0, 1), (0, 2)}, "Non-useful pairs after H")
    classes = [sum((i > 0 and (i <= 2) + (j <= 2) == t) for i, j in useful)
               for t in (2, 1, 0)]
    require(classes == [1, 18, 36], "Pair classes")
    # A spurious row would be retained by filtering only the current output.
    actual = image({x for x in base if x & 4 == 0}, head)
    naive = {z for z in split if z & 1 == 0}
    require(actual < naive and any(z & 7 == 4 for z in naive - actual), "Input filter")
    print("Marked tests 462 + 84. Sole failures 31 and 63, both repairs OK.")
    print("Equal three-gate images. Pair classes after H: 2 + 9 + 1 + 18 + 36.")


def check_projection():
    # OneCases27.r208. Input 7 is zero, so its route ends on wire 4.
    prefix = gates("R208", 13, 7)
    require(sum((16*i + j) << (8*d) for d, (i, j) in enumerate(prefix)) ==
            0x4c474656340201, "Prefix code r208")
    rows = layer(13, 6)
    pinned = {x for x in rows if not x & (1 << 7)}
    small = image(pinned, prefix[:5])
    padded = {(x & ~(1 << 4)) | ((x & (1 << 4)) << 3) for x in small}
    require(len(pinned) == 924 and image(pinned, prefix) == padded, "Pinned image")
    require({x >> 4 & 1 for x in image(rows, prefix)} == {0, 1}, "Mixed exit")
    print("r208 projection on 924 restricted inputs. Image size", len(padded))


def check_profiles():
    for label, codes, edges, length in [
        ("A", {54, 60, 180, 184, 228, 240},
         [(54, 60), (60, 180), (180, 184), (180, 228), (228, 240)], 5),
        ("B", {114, 120, 178, 184, 228, 240}, [(114, 120), (114, 178), (228, 240)], 4),
    ]:
        rows = image(layer(8, 4), gates(label, 8, 10))
        counts = sorted(sum(x >> i & 1 for x in rows) for i in range(8))
        require(rows == codes and counts == [0, 1, 2, 2, 4, 4, 5, 6], label)
        groups = [{i} for i in range(8)]
        for x, y in edges:
            require(x in rows and y in rows and (x ^ y).bit_count() == 2, "Differing pair")
            touched = [g for g in groups if any((x ^ y) >> i & 1 for i in g)]
            groups = [g for g in groups if g not in touched] + [set.union(*touched)]
        bound = 8 - len(groups)
        if any(len({sum(x >> i & 1 for i in g) for x in rows}) != 1 for g in groups):
            bound += 1
        require(bound == length, f"Component bound {label}")
        require(image(rows, gates("S" + label, 8, length)) == {240}, f"Suffix {label}")
        print(label, "profile", counts, "suffix optimum", bound)


if __name__ == "__main__":
    check_upper()
    check_overlap()
    check_projection()
    check_profiles()
    print("All printed examples passed.")
