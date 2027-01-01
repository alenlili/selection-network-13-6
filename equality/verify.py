"""Check this supplement and run both finite replays. Python 3.10+."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable
from zipfile import ZipFile
import re

HERE = Path(__file__).resolve().parent
LIST = "SHA256SUMS.txt"
ZIP = "selection-network-L4.zip"
TOP = "selection-network-L4/"


def check_files():
    files = {}
    for row in (HERE / LIST).read_text(encoding="ascii").splitlines():
        digest, name = row.split("  ", 1)
        if (not re.fullmatch("[a-f0-9]{64}", digest)
                or not re.fullmatch(r"(networks/)?[A-Za-z0-9][A-Za-z0-9._-]*", name)
                or name in files or name in (LIST, ZIP)):
            raise ValueError(f"Invalid manifest entry for {name!r}")
        payload = (HERE / name).read_bytes()
        if sha256(payload).hexdigest() != digest:
            raise ValueError(f"Digest mismatch for {name}")
        files[name] = payload
    required = {"check.py", "review.py", "verify.py", "README.md", "README.zh-CN.md",
                "SNpy-LICENSE.txt"}
    required.update(f"equality-{lang}.{fmt}" for lang in ("en", "zh") for fmt in ("pdf", "tex"))
    required.update(f"networks/{n}.txt" for n in ("6-2-4","8-4","9-4","12-6","13-6","14-7","19-4"))
    if required != set(files):
        raise ValueError("Manifest does not list the expected supplement files")
    print("PASS SHA-256", len(files), "files", flush=True)
    if (HERE / ZIP).exists():
        files[LIST] = (HERE / LIST).read_bytes()
        with ZipFile(HERE / ZIP) as archive:
            if sorted(archive.namelist()) != sorted(TOP + name for name in files):
                raise ValueError("Unexpected ZIP members")
            for name, expected in files.items():
                if archive.read(TOP + name) != expected:
                    raise ValueError(f"ZIP mismatch for {name}")
        print("PASS ZIP", len(files), "members", flush=True)


if __name__ == "__main__":
    check_files()
    for program in ("check.py", "review.py"):
        run([executable, "-I", "-B", str(HERE / program)], cwd=HERE, check=True)
    print("PASS L4 supplement")
