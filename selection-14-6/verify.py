"""Replay the two upper bounds and the closed-prefix exclusion. Python 3.10+."""
from pathlib import Path
import re

from check_lower import check

ROOT = Path(__file__).resolve().parent


def upper(path):
    gates = []
    for token in path.read_text(encoding="ascii").split():
        match = re.fullmatch(r"([0-9]|1[0-3]):([0-9]|1[0-3])", token)
        if match is None:
            raise ValueError(f"{path.name} invalid gate {token!r}")
        i, j = map(int, match.groups())
        if i == j:
            raise ValueError(f"{path.name} repeated endpoint {i}")
        gates.append((i, j))
    if len(gates) != 33:
        raise ValueError(f"{path.name} expected 33 gates, found {len(gates)}")

    six = 0
    for word in range(1 << 14):
        v = [(word >> i) & 1 for i in range(14)]
        for i, j in gates:
            v[i], v[j] = min(v[i], v[j]), max(v[i], v[j])
        if sum(v) != word.bit_count() or min(v[:6]) < max(v[6:]):
            raise ValueError(f"{path.name} failed on {word} with output {v}")
        if word.bit_count() == 6:
            if v != [1] * 6 + [0] * 8:
                raise ValueError(f"{path.name} wrong weight-six output for {word}")
            six += 1
    if six != 3003:
        raise ValueError("incomplete layer")
    print(path.name, "33 gates, 16384 inputs passed, 3003 weight-six outputs equal 63")


if __name__ == "__main__":
    upper(ROOT / "upper33.txt")
    upper(ROOT / "upper33_seed16.txt")
    check(ROOT / "closed32.txt")
    print("VERIFIED U_6(14) = 33 given the three cited base bounds")

