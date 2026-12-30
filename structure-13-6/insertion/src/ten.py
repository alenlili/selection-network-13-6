"""Direct check of the 10-line example and a negative control."""
from paths import read, remove, lengths, check, require

actual = read("0:1 0:2 3:4 5:6 3:5 7:8 3:7 5:7 0:5 7:9 1:9 1:5 1:7 5:7 7:8 5:7 2:7 2:5 4:5 2:4 4:6")
control = read("0:1 0:2 3:4 5:6 3:5 0:3 7:8 5:7 3:5 7:9 1:9 1:5 1:7 5:7 2:7 2:5 4:5 2:4 4:6 2:4 4:8")
for g in (actual, control):
    require(len(g) == 21 and not check(10, 5, g))
    low, high = lengths(10, g)
    require(max(low) == 3 and max(high) < 3)
    results = []
    for i, v in enumerate(low):
        if v == 3:
            b, contacts = remove(10, g, 0, i)
            require(len(contacts) == 3)
            check(9, 5, b)
            results.append((i, max(lengths(9, b)[0])))
    print("actual" if g is actual else "control", "low", low, "high", high, "after", results)
    if g is actual:
        require(len(results) == 6 and all(v == 3 for _, v in results))
    else:
        b, _ = remove(10, g, 0, 0)
        require(lengths(9, b)[0][1] == 4)
