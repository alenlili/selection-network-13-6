"""Canonical construction path for the recursive selector code. Python 3.10+."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import islice
from pathlib import Path
import json
import sys
from codec import (TOP, U, NEAR, RES, OPT, ALL, Slots, parent, normalized, check,
                   show, read, require, encode, decode, dumps)


def routes():
    options = {
        TOP: [(0,4),(1,4),(0,3),(1,3)],
        (12,6,27):[(0,4),(1,4),(0,3),(1,3)],
        (12,5,27):[(1,4)],
        (11,6,24):[(0,4)],
        (11,5,24):[(0,4),(1,4),(0,3)],
        (10,5,21):[(0,4),(1,4),(0,3),(1,3)],
        (9,4,18):[(0,4),(1,5),(1,4),(0,3),(1,3)],
        (9,5,18):[(1,4),(0,5),(0,4),(1,3),(0,3)],
    }
    target = defaultdict(list)
    for (n,k,m), parts in options.items():
        for e, t in parts:
            p = n-1,k-e,m-t
            require(p in ALL)
            target[p].append(((n,k,m),e,t))
    for n,k,m in sorted(NEAR | RES):
        p = n,k,m-1
        require(p in ALL)
        target[p].append(((n,k,m),U,2))
    return target


TARGET = routes()


def augment(s, base, want=None, *, routes=TARGET, deleting=parent):
    """Generate the canonical children of one canonical parent, with no global set."""
    n,k,m = s
    require(base == normalized(n, base) and len(base) == m, 'expected canonical base')
    cache = {}
    for u, e, t in routes.get(s, ()):
        if want is not None and want != u: continue
        if e not in cache: cache[e] = Slots(n, k, base, e)
        table = cache[e]
        for marks in table.candidates(t):
            g = table.build(marks)
            if e != U and check(u[0], u[1], g):
                # Any uniform gate has priority in the child.
                continue
            h = normalized(u[0], g)
            if deleting(u[0], u[1], h) == (s, base, (e, marks)):
                yield u, h, (e, marks)


def descendants(s, base):
    if s == TOP:
        yield base
        return
    for u, child, _ in augment(s, base):
        yield from descendants(u, child)


def active_selectors(s):
    """Standalone exact fallback generator for a terminal parameter triple.

    Earliest layers only. Fresh inputs are used in order within each layer.
    With an existing verified graph one can supply its canonical stream instead.
    """
    from paths import layer
    from codec import graph
    n,k,m = s
    require(s in OPT|RES)
    orig, mask = layer(n,k)

    def step(cols, a, b):
        x, y = cols[a], cols[b]
        if not (x & ~y and y & ~x):
            return
        out = list(cols)
        out[a], out[b] = x&y, x|y
        return tuple(out)

    def visit(g, cols, previous, fresh):
        active = [i for i,v in enumerate(cols) if v not in (0,mask)]
        if len(g) == m:
            if not active and normalized(n,g) == g:
                yield g
            return
        if not active or 2*(m-len(g)) < len(active):
            return
        # Reconstruct current port numbering, 0 = as yet untouched primary input.
        live = graph(n,g)[3]
        byport = {x:i for i,x in enumerate(live) if i in active and x>=n}
        ids = ([0] if fresh<n else [])+sorted(byport)
        pairs = [(p,q) for p in ids for q in ids if p<q and q>=previous]

        def choose(start, used, new, ext, values):
            for j in range(start, len(pairs)):
                p, q = pairs[j]
                if p in used or q in used or (not p and new == n):
                    continue
                a,b = sorted((byport[p] if p else new,byport[q]))
                nxt = step(values,a,b)
                if nxt is None: continue
                net = ext + ((a,b),)
                next_fresh = new + (p == 0)
                yield from visit(net, nxt, n+2*len(g), next_fresh)
                if len(net) < m:
                    yield from choose(j+1, used | ({p,q}-{0}), next_fresh, net, nxt)
        yield from choose(0, set(), fresh, g, cols)

    for d in range(1,n//2+1):
        first = tuple((2*j,2*j+1) for j in range(d))
        x = orig
        for a,b in first:
            x = step(x,a,b)
        yield from visit(first,x,n,2*d)


def from_graph(s, path):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'classes'))
    from burnside import Graph
    from indexer import generate
    from circuits import decode as realize
    g = Graph(path)
    require((g.n,g.k,g.m) == s)
    for code in generate(g):
        yield realize(g.n,code)


def parse_state(t):
    return tuple(map(int,t.split(',')))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['encode','decode','children','family','bases','routes'])
    p.add_argument('--state', type=parse_state, default=TOP)
    p.add_argument('--want', type=parse_state)
    p.add_argument('--limit', type=int, default=1)
    p.add_argument('--graph', type=Path)
    args = p.parse_args()
    s = args.state
    require(s in ALL and args.limit >= 0, 'state or limit')
    if args.mode == 'routes':
        for parent_state, outgoing in sorted(TARGET.items()):
            print(parent_state, '->', outgoing)
        return
    if args.mode == 'bases':
        require(s in OPT|RES)
        stream = from_graph(s,args.graph) if args.graph else active_selectors(s)
        for g in islice(stream,args.limit):
            print(show(g))
        return
    for line in sys.stdin:
        if args.mode == 'decode':
            print(show(decode(json.loads(line))),flush=True)
            continue
        g = read(line)
        require(len(g)==s[2])
        n,k,m = s
        code = encode(n,k,g)
        base = normalized(n,g)
        require(decode(code,top=s==TOP)==base,'roundtrip')
        if args.mode == 'encode':
            print(dumps(code),flush=True)
        elif args.mode == 'children':
            for u, h, op in islice(augment(s,base,args.want),args.limit):
                print(dumps([u,op,show(h)]),flush=True)
        else:
            for h in islice(descendants(s,base),args.limit):
                print(show(h),flush=True)

if __name__=='__main__':
    main()
