"""Read only the literal witness list. Python 3.10+, assertions on."""
from ast import parse, literal_eval, Assign
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]


def verify(n, k, gates, mask):
    # Bit x of each column corresponds to the binary input encoded by x.
    # Use threshold columns for the population at that input.
    all_bits = (1 << (1 << n))-1
    cols = [all_bits // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
    for i,j in gates:
        assert i != j and 0 <= i < n and 0 <= j < n
        cols[i],cols[j] = cols[i] & cols[j],cols[i] | cols[j]
    more = sum(1 << x for x in range(1 << n) if x.bit_count() >= k)
    less = sum(1 << x for x in range(1 << n) if x.bit_count() <= k)
    assert mask.bit_count() == k and 0 <= mask < 1 << n
    for i,x in enumerate(cols):
        if (mask >> i) & 1:
            assert more & ~x == 0
        else:
            assert less & x == 0


def route(gates, a, sign):
    d = 0
    for g in gates:
        if a in g:
            a = g[sign]
            d += 1
    return d


def cost(n, gates, x, y, sign):
    # Give x,y the two greatest or the two least distinct ranks. A comparison
    # of two special ranks counts exactly once. No deletion simulation here.
    wires = list(range(n))
    wires[x],wires[y] = (n,n+1) if sign else (-1,-2)
    total = 0
    for a,b in gates:
        wires[a],wires[b] = sorted((wires[a],wires[b]))
        total += (wires[b] >= n if sign else wires[a] < 0)
    return total


def main():
    if not __debug__:
        raise ValueError("Assertions required")
    tree = parse((HERE/"examples.py").read_text(encoding="utf8"))
    [data] = [literal_eval(a.value) for a in tree.body if isinstance(a,Assign)
              and a.targets[0].id == "CASES"]
    done = set()
    total = 0
    for label,n,k,size,mask,stats,s in data:
        gates = [(int(s[t],16),int(s[t+1],16)) for t in range(0,len(s),2)]
        assert len(gates) == size
        verify(n,k,gates,mask)
        total += 1 << n
        low,high = ([route(gates,i,b) for i in range(n)] for b in (0,1))
        peaks = tuple(max(cost(n,gates,x,y,b) for x,y in combinations(range(n),2))
                      for b in (0,1))
        assert min(low+high) >= 1 and max(low+high) <= 3
        assert (low.count(1),low.count(3),high.count(3),*peaks) == stats
        if label == "five-both":
            assert (n,k,size,mask) == (12,5,27,3968)
            assert sorted(low) == [1]+[2]*11
        if label == "six-four":
            assert (n,k,size,mask) == (12,6,27,4032)
            assert sorted(low) == [2]*8+[3]*4
        if label == "six-min":
            sources = [t for t,(a,b) in enumerate(gates)
                       if all(a not in g and b not in g for g in gates[:t])]
            pairs = []
            for p,q in combinations(sources,2):
                i,j = gates[p][1],gates[q][1]
                first_i = next(t for t in range(p+1,size) if i in gates[t])
                first_j = next(t for t in range(q+1,size) if j in gates[t])
                if first_i == first_j:
                    pairs.append(tuple(sorted((low[i],low[j]))))
            assert sorted(pairs) == [(2,3),(3,3)]
            for b in (1,2):
                verify(n,k,[(0,b)]+gates,mask)
                total += 1 << n
        print(label,mask,"low",low,"Q",peaks)
        done.add(label)
    assert {"five-both","six-four","six-min"} <= done and len(done) == 10
    print("PASS", len(done), "tables + 2 prefixes,",total,"rows")


if __name__ == "__main__":
    main()
