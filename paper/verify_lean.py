"""Inspect the pinned proof sources or replay them and the halver extension.

Python 3.10+, standard library. With no mode the program only inspects data.
--build DIR checks all 358 archived modules in a new directory, then the extension.
--compiled DIR reuses the named 353-module (or larger) build, checking only the
extension afresh. Object provenance is the caller's responsibility in this mode.
"""
import argparse
import collections
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
SHA = "ef35271cc0208888132e0afaa8c8194175214de979719df0e1615546713c9e52"
# Counts by outer proof rule, in the order branch, embedding, same-width saving.
FOLDS = {"94": (1144, 0, 1375), "104": (2452, 10022, 1173),
         "105": (5175, 28453, 964), "115": (17971, 104939, 1550),
         "126": (3355, 20885, 9)}
BATCHES = {"BalancedProof": 7045, "FiveCases": 2211, "ThreeCases": 4508,
           "OneCases": 17717}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inspect(z):
    """Count declarations in this source edition. This does not check proofs."""
    sources = {}
    for line in z.read("SHA256SUMS").decode().splitlines():
        digest, name = line.split("  ", 1)
        data = z.read(name)
        require(hashlib.sha256(data).hexdigest() == digest, f"Bad file: {name}")
        if name.endswith(".lean"):
            sources[name[:-5]] = data.decode()
    closure = set()

    def visit(module):
        if module in closure or module in {"Std", "Lean.Elab.Tactic"}:
            return
        closure.add(module)
        for dep in re.findall(r"(?m)^import[ \t]+(\S+)", sources[module]):
            visit(dep)

    visit("ExactThirteen")
    others = set(sources) - closure
    require(len(closure) == 353 and others == {
        "EveryTest", "BoundMark", "JointSieve58", "JointSieve59", "PinThirteen"
    }, "Unexpected import closure")
    print("Manifest OK. 353 final imports including ExactThirteen, 5 more in all mode.")
    counts = collections.defaultdict(collections.Counter)
    files = 0
    for name, text in sources.items():
        match = re.fullmatch(r"Fold(\d+)B\d+", name)
        if not match:
            continue
        files += 1
        for rule in re.findall(r"(?m)^theorem p\d+_\d+ : Excludes .*?:=\s*([\w.]+)", text):
            counts[match[1]][rule] += 1
    require(files == 216 and set(counts) == set(FOLDS), "Unexpected Fold modules")
    for key, expected in FOLDS.items():
        c = counts[key]
        observed = (c["LayerCache.node"] + c["IndexedCharges.node"],
                    c["LayerCache.shadow"] + c["shadow"],
                    c["ChargeStep.useBound"] + c["ChargeStep.useChild"])
        require(observed == expected and sum(observed) == sum(c.values()),
                f"Unexpected rules in Fold{key}")
        print("Fold", key, *observed, "total", sum(observed))
    # Count the named prefix declarations used in the one-hypothesis reduction.
    # Later families replace earlier proofs on the same key and same prefix.
    graph = {}
    declaration = re.compile(
        r"^theorem ([rmxz]\d+)(?: \(h : Hypotheses\))? : Excludes 13 6 29 "
        r"(0x[0-9a-f]+) :=\n  (.*?)(?:\n\n|\n#print)", re.M | re.S)
    for batch in BATCHES:
        for name, text in sources.items():
            if not re.fullmatch(batch + r"\d+", name):
                continue
            for label, code, term in declaration.findall(text):
                if label in graph:
                    require(graph[label][0] == code, f"Changed prefix for {label}")
                graph[label] = code, batch, set(re.findall(r"\b[rmxz]\d+\b", term))
    stack, visited, totals = ["r0"], set(), collections.Counter()
    while stack:
        key = stack.pop()
        if key not in visited:
            visited.add(key)
            _, batch, children = graph[key]
            totals[batch] += 1
            stack.extend(children)
    require(totals == BATCHES, "Unexpected reachable declaration counts")
    print("Reduction", dict(totals), "total", len(visited))
    print("These are source counts only.", flush=True)
    return closure


def run(cmd, cwd, env):
    subprocess.run(cmd, cwd=cwd, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", type=Path, metavar="NEW_DIR")
    mode.add_argument("--compiled", type=Path, metavar="OLEAN_DIR")
    args = parser.parse_args()
    with args.archive.open("rb") as fp:
        require(hashlib.sha256(fp.read()).hexdigest() == SHA, "Wrong archive SHA-256")
        fp.seek(0)
        with zipfile.ZipFile(fp) as z:
            closure = inspect(z)
            if not (args.build or args.compiled):
                return
            env = os.environ.copy()
            env.pop("LEAN_PATH", None)
            version = subprocess.check_output(["lean", "--version"], cwd=HERE,
                                              env=env, text=True)
            require(re.search(r"\bversion 4\.24\.0\b", version), version)
            print(version.strip(), flush=True)
            if args.build:
                dest = args.build.resolve()
                require(not dest.exists(), "Use a fresh, nonexistent build directory")
                dest.mkdir(parents=True)
                z.extractall(dest)
    if args.build:
        run([sys.executable, "-B", "replay.py", "all"], dest, env)
        builds = list(dest.glob("lean-build-*"))
        require(len(builds) == 1, "Expected one new Lean build")
        cache = builds[0]
    else:
        cache = args.compiled.resolve()
        print("Reusing compiled dependencies. Their provenance is not checked.", flush=True)
    # A reproducible identifier for the particular binary inputs, not a claim
    # that a prebuilt module has been derived from the published source.
    fingerprint = hashlib.sha256()
    for mod in sorted(closure):
        obj = cache / (mod + ".olean")
        require(obj.is_file(), f"Missing {mod}.olean")
        digest = hashlib.sha256()
        with obj.open("rb") as source:
            for chunk in iter(lambda: source.read(1 << 20), b""):
                digest.update(chunk)
        fingerprint.update(f"{digest.hexdigest()}  {obj.name}\n".encode())
    print("Local fingerprint of 353 compiled modules", fingerprint.hexdigest(), flush=True)
    env["LEAN_PATH"] = str(cache)
    run(["lean", "-j1", "ExactFourteen.lean"], HERE, env)
    print("ExactFourteen checked.", flush=True)


if __name__ == "__main__":
    main()
