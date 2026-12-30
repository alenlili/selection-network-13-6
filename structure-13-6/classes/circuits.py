"""Canonical selector circuits. Python >=3.10, standard library. Gate a:b sends min to a."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb, factorial, gcd
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def divide(x, y):
    q, r = divmod(x, y)
    require(not r, f"nonintegral count {x}/{y}")
    return q


def read_gates(text, n, m):
    fields = text.split()
    require(len(fields) == m, "gate count")
    net = []
    for token in fields:
        a, b = map(int, token.split(":"))
        require(0 <= a < n and 0 <= b < n and a != b, f"gate {token}")
        net.append((a, b))
    return tuple(net)


def gate_text(net):
    return " ".join(f"{a}:{b}" for a, b in net)


@cache
def columns(n, k):
    words = [x for x in range(1 << n) if x.bit_count() == k]
    values = tuple(sum(1 << i for i, x in enumerate(words) if x >> j & 1)
                   for j in range(n))
    return values, (1 << len(words)) - 1


def select(n, k, net, *, active=True):
    original, mask = columns(n, k)
    c = list(original)
    for a, b in net:
        x, y = c[a], c[b]
        if active:
            require((x & ~y) and (y & ~x), "inactive gate")
        c[a], c[b] = x & y, x | y
    require(all(t in (0, mask) for t in c) and c.count(mask) == k,
            "not a selector")
    return tuple(i for i in range(n) if c[i] == mask)


def raw_layers(n, net):
    """Port 0 denotes any unused input. Gate j (zero based) emits 2j+1,2j+2."""
    port = [0] * n
    depth = [0] * n
    layers = defaultdict(list)
    for j, (a, b) in enumerate(net):
        h = max(depth[a], depth[b]) + 1
        layers[h].append((port[a], port[b], j))
        port[a], port[b] = 2*j+1, 2*j+2
        depth[a] = depth[b] = h
    require(0 not in port, "untouched input")
    return tuple(layers[h] for h in range(1, len(layers)+1))


def canonical(n, net):
    """Returns the least layered code and the number of gate automorphisms.

    The selector property is checked separately. Terminal colours are intrinsic
    on selectors, inferred from the unlabelled network on the entire k-layer.
    """
    groups = raw_layers(n, net)
    d = len(groups[0])
    orders = []
    for p in permutations(range(d)):
        port_map = {0: 0}
        for pos, (_, _, original) in zip(p, groups[0]):
            port_map[2*original+1] = 2*pos+1
            port_map[2*original+2] = 2*pos+2
        orders.append(port_map)
    code = [((0, 0),) * d]
    used = d
    for layer in groups[1:]:
        least, best = None, []
        for table in orders:
            row = sorted((min(table[a], table[b]), max(table[a], table[b]), j)
                         for a, b, j in layer)
            key = tuple((a, b) for a, b, _ in row)
            if least is not None and least < key:
                continue
            if least is None or least > key:
                least, best = key, []
            for i, (_, _, j) in enumerate(row, used):
                table[2*j+1], table[2*j+2] = 2*i+1, 2*i+2
            best.append(table)
        orders = best
        code.append(least)
        used += len(layer)
    return tuple(code), len(orders)


def decode(n, code):
    """Realize by min to smaller numeric wire at every gate. Winners are the last k."""
    live, fresh, out = {}, iter(range(n)), []
    for layer in code:
        for i, j in layer:
            a = live.pop(i) if i else next(fresh)
            b = live.pop(j) if j else next(fresh)
            x, y = sorted((a, b))
            live[2*len(out)+1], live[2*len(out)+2] = x, y
            out.append((x, y))
    require(len(live) == n, "unused wire in code")
    return tuple(out)


def extensions(code):
    """Count linear extensions by subsets of gates still present, removing sinks."""
    out = [0] * sum(map(len, code))
    for j, (x, y) in enumerate(pair for layer in code for pair in layer):
        for p in (x, y):
            if p:
                out[(p-1)//2] |= 1 << j

    @cache
    def count(bits):
        if not bits:
            return 1
        total = 0
        remaining = bits
        while remaining:
            b = remaining & -remaining
            if not (out[b.bit_length()-1] & bits):
                total += count(bits ^ b)
            remaining ^= b
        return total

    value = count((1 << len(out)) - 1)
    count.cache_clear()
    return value


def global_classes(code, aut, coprime):
    """Count physical traces up to global renaming by Burnside on wire pairings."""
    d = len(code[0])
    m = sum(map(len, code))
    if coprime:
        return divide(1 << (m-d), aut)
    pairs = tuple(e for row in code for e in row)
    where = {e: i for i, e in enumerate(pairs) if i >= d}
    total, group_order = 0, 0
    for p in permutations(range(d)):
        image = list(p)
        flip = [0] * d
        for x, y in pairs[d:]:
            a, b = (2*image[(v-1)//2] + 1 + (v-1) % 2 if v else 0
                    for v in (x, y))
            q = where.get((min(a, b), max(a, b)))
            if q is None:
                break
            image.append(q)
            flip.append(int(a > b))
        if len(image) < m:
            continue
        group_order += 1
        unseen = set(range(d, m))
        cycles = 0
        while unseen:
            j, parity = min(unseen), 0
            while j in unseen:
                unseen.remove(j)
                parity ^= flip[j]
                j = image[j]
            if parity:
                break
            cycles += 1
        else:
            total += 1 << cycles
    require(group_order == aut, "automorphism order mismatch")
    return divide(total, aut)


def weights(n, k, code, aut):
    m, d = sum(map(len, code)), len(code[0])
    order = extensions(code)
    g = global_classes(code, aut, gcd(n, k, m) == 1)
    t = divide((factorial(k) * factorial(n-k)) << (m-d), aut)
    p = divide(factorial(n) * order, aut << d)
    require(t * order * comb(n, k) == p << m, "double count")
    return dict(C=1, G=g, T=t, P=p, W=t*order, L=order)


def representatives(n, k, m, records, strict=False, emit=None):
    """Validate a list and sum exact weights for distinct circuit classes."""
    seen, hist, total, size = set(), Counter(), Counter(), 0
    for size, line in enumerate(records, 1):
        try:
            net = read_gates(line, n, m)
            select(n, k, net)
            code, aut = canonical(n, net)
            if code in seen:
                require(not strict, "duplicate class")
                continue
            seen.add(code)
            normal = decode(n, code)
            require(select(n, k, normal) == tuple(range(n-k, n)),
                    "canonical realization")
            info = weights(n, k, code, aut)
            hist[len(code[0]), len(code), aut] += 1
            total.update({x: info[x] for x in ("C", "G", "T", "P", "W")})
            if emit:
                print(gate_text(normal), file=emit)
        except (ValueError, KeyError, StopIteration) as err:
            raise ValueError(f"record {size}: {err}") from err
    require(size, "empty list")
    return size, hist, total


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("records", type=Path)
    parser.add_argument("--strict", action="store_true", help="reject duplicate classes")
    parser.add_argument("--expected-P", type=int, help="compare with independent path count")
    parser.add_argument("--write", type=Path, help="write one standard gate list per class")
    args = parser.parse_args()
    require(1 <= args.k < args.n <= 14 and 1 <= args.m <= 40, "parameter range")
    from contextlib import nullcontext
    with args.records.open(encoding="ascii") as stream, (
        args.write.open("x", encoding="ascii", newline="\n") if args.write else nullcontext()
    ) as out:
        size, hist, total = representatives(args.n, args.k, args.m, stream, args.strict, out)
    print("records", size)
    print("first depth aut classes")
    for key, value in sorted(hist.items()):
        print(*key, value)
    print(" ".join(f"{key}={total[key]}" for key in ("C", "G", "T", "P", "W")))
    if args.expected_P is not None:
        require(total["P"] == args.expected_P, "path mass differs")
        print("verified against supplied P")


if __name__ == "__main__":
    try:
        main()
    except ValueError as err:
        sys.exit(str(err))
