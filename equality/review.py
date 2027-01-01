"""Independent bit-column replay. Only the gate data are shared with check.py."""
import itertools as it
import runpy
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
data = runpy.run_path(str(root / "check.py"))


def gates(s):
    return [tuple(map(int, t.split(":"))) for t in s.split()]


def cube(n):
    # Bit x of column i represents input x's bit i.
    c = []
    for i in range(n):
        w = 1 << i
        col = ((1 << w)-1) << w
        while 2*w < 1 << n:
            w *= 2
            col |= col << w
        c.append(col)
    return c


def weights(c):
    layers = [(1 << (1 << len(c))) - 1]
    for col in c:
        layers = [(a & ~col) | (b & col) for a, b in zip(layers+[0], [0]+layers)]
    return layers


def play(c, net):
    out = list(c)
    for i, j in net:
        out[i], out[j] = out[i] & out[j], out[i] | out[j]
    return out


def good(out, w, ranks, ignore=None):
    for k in ranks:
        layer = w[k]
        if ignore is not None:
            layer &= ~ignore
        if sum((x & layer) == layer for x in out) != k:
            return False
    return True


def profile(n, net, side):
    d = [0]*n
    for i, j in reversed(net):
        d[i] = d[j] = 1+d[(i,j)[side]]
    return d


def openings(n, net):
    parents = [None]*n
    found = set()
    for i, j in net:
        p, q = parents[i], parents[j]
        if p is q is None:
            parents[i], parents[j] = "L", "H"
            continue
        if "-" not in (p,q):
            found.add("I" if None in (p,q) else "II" if p == q else "X")
        parents[i] = parents[j] = "-"
    return sorted(found)


def marks(n, net, ranks, z, fixed=None):
    # Contract the minimum route, carrying the surviving wire name across a bypass.
    labels = list(range(n))
    base = []
    for i,j in net:
        if z not in (labels[i],labels[j]):
            base.append((labels[i],labels[j]))
        elif labels[j] == z:
            labels[i],labels[j] = labels[j],labels[i]
    assert len(net)-len(base) == 3
    c = cube(n)
    w = weights(c)
    live = sorted(set(range(n))-{z})
    target = play(c,base)
    assert good(target,w,ranks,c[z])
    # Compare prescribed target on all Hamming layers using columns.
    def failures(out, k, rows):
        for i in live:
            if target[i] & w[k] & ~c[z]:
                rows &= out[i]
            else:
                rows &= ~out[i]
        return rows
    summary = Counter()
    if fixed:
        a,b = fixed
        tail = base[:]
        tail.remove(fixed)
        core = play(c,tail)
        defects = 0
        for k in ranks:
            rows = w[k] & ~c[z]
            defects |= rows ^ failures(core,k,rows)
        assert defects and not defects & (~c[a] | c[b])
        options = [((a,b,h), [(z,h),fixed,(z,a)], not defects & c[h])
                   for h in live if h not in fixed]
    else:
        tail = base
        options = [((b,h), [(z,b),(z,h)], True) for b,h in it.combinations(live,2)]
    for pos in range(len(tail)+1):
        # Count each edge just once, at its creation.
        for i in (live if pos == 0 else tail[pos-1]):
            left,right = tail[:pos],tail[pos:]
            cut = play(c, ([fixed] if fixed else [])+left)
            before = cut[i]
            cut[i] = (1 << (1 << n))-1
            repaired = play(cut,right)
            bad = 0
            for k in ranks:
                rows = w[k-1] & ~c[z]
                bad |= rows ^ failures(repaired,k,rows & ~before)
            for support,head,src in options:
                hit = bad
                for h in support:
                    hit &= c[h]
                lifted = play(c,head+left+[(z,i)]+right)
                works = good(lifted,w,ranks)
                assert works == (src and not hit), (n,pos,i,support)
                summary[int(src),int(not hit)] += 1
    expected = {8: (609, 16), 6: (51, 12), 12: (495, 1), 14: (781, 3)}
    assert (sum(summary.values()), summary[1,1]) == expected[n]
    assert summary[1,1] and summary[1,0]
    if n == 12:
        assert (summary[1,0], summary[0,1]) == (54, 2)
    print('marks', n, sum(summary.values()), dict(summary))


def second(n,net):
    # Follow each possible runner-up directly, with the largest already marked.
    vals = {}
    for x,y in it.permutations(range(n),2):
        pair = x,y
        d = 0
        for i,j in net:
            if x in (i,j):
                x = j
                if y in (i,j):
                    y = i
            elif y in (i,j):
                y = j
                d += 1
        vals[pair] = d
    if n == 9:
        subset = [vals[i,i+1] for i in (2,4,6)]
        assert subset == [4,4,3]
    else:
        subset = [vals[i+a,i+b] for i in (4,8,12) for a,b in [(0,1),(2,3),(0,2)]]
        assert subset == [7]*6+[6]*3
    return subset


def main():
    six,eight,nine,twelve,thirteen,fourteen,nineteen = (
        gates((root / "networks" / (name + ".txt")).read_text(encoding="ascii"))
        for name in ("6-2-4","8-4","9-4","12-6","13-6","14-7","19-4"))
    assert six == [(j,i) for i,j in gates(data["SIX"])]
    for net,key in zip((eight,nine,twelve,thirteen,fourteen),
                       ("EIGHT","NINE","TWELVE","THIRTEEN","FOURTEEN")):
        assert net == gates(data[key])
    assert nineteen == data["boundary_19"]()[0]
    for n,net,ranks in [(6,six,[2,4]),(8,eight,[4]),(9,nine,[4]),(12,twelve,[6]),
                        (13,thirteen,[6]),(14,fourteen,[7]),(19,nineteen,[4])]:
        c = cube(n)
        w = weights(c)
        out = play(c,net)
        assert good(out,w,ranks)
        for k in ranks:
            top = [i for i in range(n) if out[i] & w[k]]
            assert len(top) == k
            for i in top:
                assert all(not out[j] & ~out[i] for j in range(n) if j not in top)
        ps = [profile(n,net,d) for d in [0,1]]
        print(n,len(net),openings(n,net),[dict(Counter(p)) for p in ps])
        if n == 8:
            assert [p.count(3) for p in ps] == [2,0] and openings(n,net)==['I']
        if n == 12:
            assert openings(n,net)==['II']
        if n in (9,19):
            D = 2 if n == 9 else 3
            assert set(ps[1]) == {D}
            d = second(n,net)
            assert max(d) >= D + (2 if D==2 else 4)
            print("specified second deletion costs",d)
    marks(8,eight,[4],0)
    marks(6,six,[2,4],3,(1,0))
    marks(12,twelve,[6],0,(2,3))
    marks(14,fourteen,[7],2,(4,8))
    left,right = [(0,1),(2,3),(0,3)],[(0,3),(0,1),(2,3)]
    for k in range(5):
        xs = [x for x in it.product((0,1),repeat=4) if sum(x)==k]
        assert {tuple(play(x,left)) for x in xs} == {tuple(play(x,right)) for x in xs}
    assert any(play(x,left)!=play(x,right) for x in it.product((0,1),repeat=4))
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (no -O).")
    main()
