"""A bijective recursive code for all optimal 13-input 6-selectors.

No inputs are labelled in the quotient. A slot is an original input or the
low / high output of a specific gate. Canonical order agrees with classes.
"""
from itertools import permutations
from functools import cache
from collections import defaultdict
from paths import lengths, check, erase, show, read, layer, require, remove
import json

TOP = (13, 6, 30)
# Uniform comparisons have kind 2. Delete them before following a path.
U = 2
OPT = {(12, k, 26) for k in (5, 6)} | {(11, k, 23) for k in (4, 5, 6)}
OPT |= {(10, k, 20) for k in (4, 5, 6)} | {(9, k, 17) for k in (4, 5)}
OPT |= {(8, 4, 14), (8, 3, 13), (8, 5, 13)}
RES = {(8, 4, 15)} | {(8, k, m) for k in (3, 5) for m in (14, 15)}
NEAR = {(12, k, 27) for k in (5, 6)} | {(11, k, 24) for k in (5, 6)}
NEAR |= {(10, 5, 21), (9, 4, 18), (9, 5, 18)}
ALL = OPT | RES | NEAR | {TOP}


def graph(n, g):
    """Consumer source pairs and dependency masks in input/gate slot order."""
    live = list(range(n))
    line, anc, pred = list(live), [0]*n, []
    for a, b in g:
        p, q = live[a], live[b]
        pred.append((p, q))
        mask = anc[p] | anc[q] | (1 << p) | (1 << q)
        live[a], live[b] = len(line), len(line)+1
        line.extend((a, b))
        anc.extend((mask, mask))
    return pred, line, anc, live


def normalize(n, g):
    """Canonical gate sequence and one bijection from old slots to new slots."""
    pred, _, _, _ = graph(n, g)
    level = [0]*n
    groups = defaultdict(list)
    for j, (x, y) in enumerate(pred):
        h = max(level[x], level[y])+1
        groups[h].append(j)
        level.extend((h, h))
    # Non-root gates always have at least one distinct nonzero input port.
    # All initial labels are temporary zeros until the final numbering.
    sources = groups[1]
    options = []
    for p in permutations(sources):
        port = [0]*(n+2*len(g))
        for at, j in enumerate(p):
            port[n+2*j], port[n+2*j+1] = n+2*at, n+2*at+1
        options.append((port, p))
    for h in range(2, len(groups)+1):
        best, keep = None, []
        for port, order in options:
            row = []
            for i in groups[h]:
                x, y = pred[i]
                u, v = sorted((port[x], port[y]))
                row.append((u, v, i))
            row.sort()
            sig = tuple((u, v) for u, v, _ in row)
            if best is not None and best < sig:
                continue
            if best is None or sig < best:
                best, keep = sig, []
            for t, (_, _, j) in enumerate(row, len(order)):
                port[n+2*j], port[n+2*j+1] = n+2*t, n+2*t+1
            keep.append((port, order + tuple(j for _, _, j in row)))
        options = keep
    port, order = min(options, key=lambda q:q[1])
    fresh, normal, wire = 0, [], list(range(n))
    for i in order:
        pair = []
        for p in sorted(pred[i], key=lambda x:(port[x], x)):
            if p < n:
                port[p] = fresh
                fresh += 1
            pair.append(wire[port[p]])
        a, b = sorted(pair)
        normal.append((a, b))
        wire.extend((a, b))
    require(fresh == n and sorted(port) == list(range(len(port))), 'slot bijection')
    return tuple(normal), tuple(port)


def normalized(n, g):
    return normalize(n, g)[0]


def qualify(n, g, e, i, f, length):
    h, _ = remove(n, g, e, i)
    return max(lengths(n-1, h)[f]) >= length


def choose(n, k, g):
    """A deterministic forward rule. Called only on a canonical selector."""
    s = n, k, len(g)
    require(s in ALL, ('unsupported state', s))
    dead = check(n, k, g)
    if s in OPT:
        require(not dead, 'inactive optimal')
        return None
    if dead:
        require(s != TOP, 'inactive optimum')
        return U, dead[0]
    if s in RES:
        return None
    paths = lengths(n, g)

    def possible(e, h, f=None, total=0):
        for i, length in enumerate(paths[e]):
            if length == h and (f is None or qualify(n, g, e, i, f, total)):
                return e, i
        return None

    if n == 13:
        # If no low triple exists, the dichotomy guarantees high 3 + high 4.
        rule = possible(0, 4) or possible(1, 4) or possible(0, 3) or possible(1, 3, 1, 4)
    elif n == 12 and k == 5:
        rule = possible(1, 4)
    elif n == 12:
        # The disjoint branch descends via high first, then low.
        rule = (possible(0, 4) or possible(1, 4) or possible(0, 3, 0, 4)
                or possible(1, 3, 1, 4) or possible(1, 3, 0, 3))
    elif n == 11 and k == 6:
        rule = possible(0, 4)
    elif n == 11:
        rule = possible(0, 4) or possible(1, 4) or possible(0, 3)
    elif n == 10:
        rule = possible(0, 4) or possible(1, 4) or possible(1, 3) or possible(0, 3)
    else:
        # At 9 inputs either polarity leads to (8,3/4/5), never more than 15 gates.
        balanced = k-4
        rule = (possible(balanced, 4) or possible(1-balanced, 5)
                or possible(1-balanced, 4) or possible(balanced, 3) or possible(1-balanced, 3))
    require(rule is not None, ('outside the reachable subfamily', s))
    return rule


def parent(n, k, g):
    """Return base state, canonical base, and (kind, slots) relative to it."""
    return splice(n,k,g,choose(n,k,g),ALL)


def splice(n,k,g,rule,states):
    if rule is None:
        return None
    e, where = rule
    if e == U:
        t, reverse = where
        x, y = graph(n, g)[0][t]
        marks = (y, x) if reverse else (x, y)
        h = erase(g, t, reverse)
    else:
        h, marks = remove(n, g, e, where)
        n, k = n-1, k-e
    s = n, k, len(h)
    require(s in states and len(set(marks)) == len(marks), ('parent rule', s))
    base, trans = normalize(n, h)
    return s, base, (e, tuple(trans[x] for x in marks))


class Slots:
    """Lift a selector by one uniform gate, one low path, or one high path."""
    def __init__(self, n, k, g, e):
        require(e in (0, 1, U))
        self.n, self.k, self.g, self.e = n, k, g, e
        pred, line, anc, live = graph(n, g)
        self.pred, self.line, self.anc = pred, line, anc
        self.size = len(line)
        x, mask = layer(n, k)
        val = list(x)
        for p, q in pred:
            val.extend((val[p]&val[q], val[p]|val[q]))
        out = {v for v in live if val[v] == mask}
        require(len(out) == k and all(val[v] in (0, mask) for v in live), 'invalid base')
        self.mask = mask
        if e == U:
            self.val = val
            return
        # For a high path, complement the input bits and exchange min / max.
        w = k-1 if e == 0 else k+1
        x, self.mask = layer(n, w)
        val = [v if not e else v ^ self.mask for v in x]
        for p, q in pred:
            a, b = val[p], val[q]
            val.extend((a|b, a&b) if e else (a&b, a|b))
        self.val = val
        fail = [0]*self.size
        for v in live:
            if (v not in out) != bool(e):
                fail[v] = self.mask
        for t in range(len(g)-1, -1, -1):
            p, q = pred[t]
            lo, hi = fail[n+2*t+e], fail[n+2*t+1-e]
            fail[p] = ~val[p]&((val[q]&lo)|(~val[q]&hi))
            fail[q] = ~val[q]&((val[p]&lo)|(~val[p]&hi))
        self.fail = fail
        require(not any(fail[:n]), 'failure at a primary input')

    def allowed(self, marks):
        if not all(type(i) is int and 0 <= i < self.size for i in marks):
            return False
        if self.e == U:
            if len(marks) != 2: return False
            a, b = marks
            return (a != b and not (self.anc[a]>>b&1 or self.anc[b]>>a&1)
                    and not self.val[a]&~self.val[b])
        ban, remain = 0, self.mask
        for x in marks:
            if ban>>x&1 or self.fail[x]&remain:
                return False
            ban |= self.anc[x] | (1 << x)
            remain &= self.val[x]
        return not remain

    def candidates(self, size):
        if self.e == U:
            require(size == 2)
            for i in range(self.size):
                for j in range(self.size):
                    if self.allowed((i, j)):
                        yield i, j
            return
        def visit(path, ban, remain):
            free = ((1 << self.size)-1) ^ ban
            while free:
                bit = free & -free
                free ^= bit
                i = bit.bit_length()-1
                if self.fail[i] & remain:
                    continue
                r = self.val[i] & remain
                if len(path)+1 == size:
                    if not r:
                        yield path+(i,)
                elif r:
                    yield from visit(path+(i,), ban | self.anc[i] | bit, r)
                # An earlier empty remainder makes a later contact redundant.
        yield from visit((), 0, self.mask)

    def build(self, marks):
        require(self.allowed(marks), ('invalid insertion', self.e, marks))
        n, e = self.n, self.e
        out, done = [], set()
        def ready(x):
            if x >= n:
                visit((x-n)//2)
        def visit(t):
            if t not in done:
                for x in self.pred[t]:
                    ready(x)
                done.add(t)
                out.append(self.g[t])
        for x in marks:
            ready(x)
            if e != U:
                out.append((self.line[x], n) if e else (n, self.line[x]))
        if e == U:
            out.append(tuple(self.line[x] for x in marks))
        for t in range(len(self.g)):
            visit(t)
        return tuple(out)


def encode(n, k, g):
    g = normalized(n, g)
    ops = []
    while True:
        step = parent(n, k, g)
        if step is None:
            return n, k, show(g), tuple(reversed(ops))
        (n, k, _), g, op = step
        ops.append(op)


def decode(code, top=True):
    require(type(code) in (tuple,list) and len(code)==4, 'code must have four fields')
    n, k, text, ops = code
    require(type(n) is int and type(k) is int and type(text) is str and type(ops) in (tuple,list),
            'invalid code fields')
    require((n,k) in {(a,b) for a,b,_ in OPT|RES}, 'base parameters')
    g = read(text)
    require((n, k, len(g)) in OPT | RES and parent(n, k, g) is None, 'not a base')
    require(show(g) == text and g == normalized(n, g), 'noncanonical base')
    for op in ops:
        require(type(op) in (tuple,list) and len(op)==2,'invalid operation')
        e, raw = op
        require(type(e) is int and e in (0,1,U) and type(raw) in (tuple,list),
                'invalid operation fields')
        marks = tuple(raw)
        x = Slots(n, k, g, e).build(marks)
        a, b = (n, k) if e == U else (n+1, k+e)
        normal = normalized(a, x)
        wanted = (n, k, len(g)), g, (e, marks)
        require(parent(a, b, normal) == wanted, 'noncanonical child')
        n, k, g = a, b, normal
    if top:
        require((n, k, len(g)) == TOP, 'not a top code')
    return g


def dumps(c):
    return json.dumps(c, separators=(',', ':'))

