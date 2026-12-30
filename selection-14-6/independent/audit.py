"""Run the independent layer exclusion, both readers and adversarial checks.
Run python -B independent/audit.py with a C++14 compiler available.
"""
import hashlib
from itertools import combinations
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OFFICIAL = HERE.parent
cc = os.environ.get("CXX", "g++")
sys.dont_write_bytecode = True

def digest(p):
    print(p.name, hashlib.sha256(p.read_bytes()).hexdigest())

print("Python", platform.python_version())
print(subprocess.check_output([cc, "--version"], text=True).splitlines()[0])
checker = OFFICIAL / "check_lower.py"
proof = OFFICIAL / "closed32.txt"
for p in [checker, proof, HERE / "audit.py", HERE / "layers.cpp", HERE / "rows.cpp"]:
    digest(p)
original = proof.read_text(encoding="ascii")
with tempfile.TemporaryDirectory() as work:
    executables = {}
    for stem in ("layers", "rows"):
        exe = Path(work) / (stem + (".exe" if os.name=="nt" else ""))
        args = [cc, "-std=c++14", "-O2", "-Wall", "-Wextra", "-pedantic", str(HERE / (stem+".cpp")), "-o", str(exe)]
        subprocess.run(args, check=True)
        executables[stem]=exe
        result = subprocess.run([exe], input=original if stem=="rows" else "", text=True,
                                capture_output=True, check=True)
        print(stem, result.stdout, sep="\n", end="")
    print("Python certificate replay")
    check = runpy.run_path(str(checker))["check"]
    check(proof)

    # These objects let the Python reader consume modified bytes in memory only.
    class Copy:
        def __init__(self, content):
            self.content=content

        def read_text(self, encoding):
            return self.content

    pairs = list(combinations(range(14),2))
    template=[line.split() for line in original.splitlines()]
    def mutate(item, gate, replacement):
        data=[fields[:] for fields in template]
        row=next(row for row in data if row[0]==item)
        j=0 if gate is None else pairs.index(gate)+1
        if replacement is None:
            row.pop(j)
        else:
            row[j]=replacement
        return "\n".join(" ".join(fields) for fields in data)+"\n"

    cases = {
        "missing root": original.split("\n",1)[1],
        "missing branch": mutate("*",(12,13),None),
        "useful as permutation": mutate("*",(0,1),"="),
        "noninjective reference": mutate("*",(0,1),"1/0023456789abcd"),
        "wrong image": mutate("*",(0,1),"1/1023456789abcd"),
        "deeper same image": mutate("01",None,"0101"),
        "duplicate pin": mutate("*",(0,1),"+00"),
        "zero equality": mutate("*",(0,1),"-0"),
        "one equality": mutate("01",(1,2),"+0"),
        "two ones equality": mutate("012313",(1,5),"+02"),
    }
    for name, altered in cases.items():
        try:
            check(Copy(altered))
        except ValueError as e:
            official=str(e)
        else:
            raise ValueError("Official reader accepted "+name)
        other=subprocess.run([executables["rows"]], input=altered, text=True, capture_output=True)
        if other.returncode!=1 or not other.stderr.startswith("rejected at node "):
            raise ValueError("Unexpected result: "+name)
        print(name, official, other.stderr.strip(), sep=" | ")
    print("PASS",len(cases),"mutations rejected by each reader")

runpy.run_path(str(HERE / "upper_check.py"))
