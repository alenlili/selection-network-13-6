"""four-step independent replay. Run python -B recurrence/audit/review.py.
Uses the published L3 graph (verify data/classes/audit12.py separately) and L1 coverage.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

BASE = Path(__file__).resolve().parents[2] / "data"
WIRES = range(12)
PAIRS = tuple(combinations(WIRES, 2))
BIT = tuple(1 << i for i in WIRES)
PACK = [sum(1 << (10*i) for i in WIRES if x & BIT[i]) for x in range(4096)]


def layer(k):
    return frozenset(x for x in range(4096) if x.bit_count() == k)


def apply(rows, i, j):
    flip = BIT[i] | BIT[j]
    return frozenset(x ^ flip if (x & flip) == BIT[i] else x for x in rows)


def counts(rows):
    s = sum(PACK[x] for x in rows)
    return tuple((s >> (10*i)) & 1023 for i in WIRES)


def rename(rows, p):
    # Tables of partial permutations on the two halves of a word.
    lo = [0]
    hi = [0]
    for i in range(6):
        lo += [x | BIT[p[i]] for x in lo]
        hi += [x | BIT[p[i+6]] for x in hi]
    return frozenset(lo[x & 63] | hi[x >> 6] for x in rows)


def profiles(k):
    data = (BASE / f"l1/u12_{k}.tree").read_bytes()
    assert sha256(data).hexdigest() == {
        5: "a66c377fc5d86069c55f79d88b4ca0257bdb210a555ce5a2d4f5ece2c1f66922",
        6: "49538570cefd901c40786c2c596a7dfd5a38d8069c143a17b5599b613c088773"
    }[k]
    assert data[:7] == b"T14\1\14" + bytes([k,26])
    stack = [layer(k)]
    P = [set() for _ in range(27)]
    P[26].add((0,)*(12-k)+(1,)*k)
    for t in data[7:]:
        if t in (0,255):
            r = stack.pop()
            if t:
                P[len(stack)].add(tuple(sorted(counts(r))))
        else:
            i,j = divmod(t,16)
            assert i < j < 12 and len(stack) < 26
            stack.append(apply(stack[-1],i,j))
    assert not stack and sum(map(len,P)) == {5:135904,6:2121}[k]
    return P


def five():
    P = profiles(5)
    path = {}
    # Bit d means a low route has travelled distance d. At length
    # two, block *any* further touch. No column-constancy inference.
    @cache
    def visit(d, rows, distances):
        assert visit.cache_info().misses <= 60000
        if d == 26:
            assert len(rows) == 1 and 1 not in distances
            return frozenset([any(x & 2 for x in distances)])
        result = set()
        fresh = [i for i in WIRES if distances[i] == 1]
        for i,j in PAIRS:
            if (distances[i] | distances[j]) & 4:
                continue
            used = [a for a in (i,j) if distances[a] == 1]
            if used != fresh[:len(used)]:
                continue
            y = apply(rows,i,j)
            c = counts(y)
            # A two-step arrival must terminate now, on a zero column.
            if (distances[i] | distances[j]) & 2 and c[i]:
                continue
            if tuple(sorted(c)) not in P[d+1]:
                continue
            r = list(distances)
            r[i],r[j] = (r[i] | r[j]) << 1,0
            order = sorted(WIRES,key=lambda a:(r[a],-c[a]))
            p = tuple(order.index(a) for a in WIRES)
            answer = visit(d+1,rename(y,p),tuple(r[a] for a in order))
            if answer and d not in path:
                path[d] = i,j,p
            result.update(answer)
        return frozenset(result)

    ans = visit(0,layer(5),(1,)*12)
    print("5 cap two: any one-step exit?",sorted(ans),visit.cache_info(),flush=True)
    assert ans == {False}
    names = list(WIRES)
    gates = []
    for d in range(26):
        i,j,p = path[d]
        gates.append((names[i],names[j]))
        names = [names[p.index(t)] for t in WIRES]
    return gates


def graph():
    data = (BASE / "classes/half12.graph").read_bytes()
    assert sha256(data).hexdigest() == "499c9baa0b249ffb749c1a7fecd280e4dcf6c5d8eac08b7a194ff6d5c4c9ff9c"
    lines = iter(data.splitlines())
    assert list(map(int,next(lines).split())) == [12,6,26,2254]
    adj = [[] for _ in range(2255)]
    for row in lines:
        u,v,i,j,*p = map(int,row.split())
        assert i < j and v < u
        adj[u].append((v,i,j,tuple(p)))
    return adj


def local(adj):
    # Floating records: (position, low distance, high output). High -1
    # means consumed in HH. Once distance reaches 3 its position is immaterial.
    # High -2 means no HH, records then only track low distance.
    @cache
    def visit(u, raw, records):
        assert visit.cache_info().misses <= 300000
        if not u:
            assert not raw
            return frozenset([(0,0,sum(h == -1 for _,_,h in records))])
        result = set()
        for v,i,j,p in adj[u]:
            touch = {i,j}
            fresh = raw & touch
            big = sum(h in touch for _,_,h in records)
            small = sum(a in touch and d == 1 and h != -3 for a,d,h in records)
            assert not (fresh and (big or small)), "overlap"
            hh = (big == 2)
            rest = []
            add = 0
            for a,d,h in records:
                if h in touch:
                    h = -1 if hh else -2
                if a in touch:
                    a,d = i,d+1
                    if d == 3:
                        add += 1 if h == -3 else 2
                        a = -1
                if d < 3 or h >= 0:
                    rest.append((p[a] if a >= 0 else a,d,p[h] if h >= 0 else h))
            if fresh:
                # -3 = a single previously untouched input, not a source pair.
                rest.append((p[i],1,p[j] if len(fresh)==2 else -3))
            for n,m,e in visit(v,frozenset(p[t] for t in raw-touch),tuple(sorted(rest))):
                result.add((n+add,m+hh,e))
        return frozenset(result)
    ans = visit(2254,frozenset(WIRES),())
    print("6 (long, HH, exceptions)",sorted(ans),visit.cache_info(),flush=True)
    assert ans and all(n>=6 and e<=1 and m>e for n,m,e in ans)


def replacement(adj):
    # First branch follows the L3 graph. Second branch is a full set of
    # words, always in the first branch's coordinates. No second graph
    # search or alignment of two sets of local names.
    P = profiles(6)
    depth = Counter()
    @cache
    def visit(d,u,rows):
        depth[d] += 1
        assert visit.cache_info().misses <= 120000
        if not u:
            assert d == 26
            return True
        for v,i,j,p in adj[u]:
            y = apply(rows,i,j)
            if tuple(sorted(counts(y))) in P[d+1] and visit(d+1,v,rename(y,p)):
                return True
        return False

    [(v,_,_,p)] = [edge for edge in adj[2254] if edge[1:3] == (0,1)]
    ans = visit(1,v,rename(apply(layer(6),0,2),p))
    print("6 change source?",ans,sorted(depth.items()),flush=True)
    assert not ans


def test_layer(n,k,gates):
    words = {x for x in range(1 << n) if x.bit_count() == k}
    for a,b in gates:
        assert 0 <= a < n and 0 <= b < n and a != b
        mask = (1 << a) | (1 << b)
        words = {x ^ mask if (x & mask) == (1 << a) else x for x in words}
    assert len(words) == 1
    return words.pop()


def project(n, gates, deleted, side):
    remain = [i for i in range(n) if i not in deleted]
    names = [remain.index(i) if i in remain else None for i in range(n)]
    out = []
    for a,b in gates:
        if None not in (names[a],names[b]):
            out.append((names[a],names[b]))
        elif names[a] is not None or names[b] is not None:
            active = names[b] if names[a] is None else names[a]
            names[a],names[b] = (active,None) if side else (None,active)
    return out


def lengths(n,gates):
    d = [0]*n
    for a,b in reversed(gates):
        d[a] = d[b] = d[a]+1
    return d


def examples(gates):
    assert test_layer(12,5,gates).bit_count() == 5
    assert set(lengths(12,gates)) == {2}
    print("cap two example", " ".join(f"{a}:{b}" for a,b in gates))
    for side in [0,1]:
        tally = Counter()
        for i,j in PAIRS:
            g = project(12,gates,[i,j],side)
            h = project(11,project(12,gates,[i],side),[j-1],side)
            assert g == h
            test_layer(10,5-2*side,g)
            long = sum(d>2 for d in lengths(10,g))
            assert side or long <= 4
            tally[len(g)] += 1
        print("double deletion",side,"remaining sizes",sorted(tally.items()))
    root = BASE
    t = json.loads((root/"top6_of_13_L30D9.json").read_text())
    s = (root/"upper33.txt").read_text()
    for n,code in [(13,t["comparators"]),(14,[tuple(map(int,x.split(":"))) for x in s.split()])]:
        assert len(code) == 3*n-9
        target = test_layer(n,6,code)
        assert target == (sum(1<<i for i in t["outputs"]) if n==13 else 63)
        print("upper",n,len(code),target)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    adj = graph()
    local(adj)
    replacement(adj)
    examples(five())
    print("PASS four-step audit conditional on L1 coverage, optima and verified L3 graph")
