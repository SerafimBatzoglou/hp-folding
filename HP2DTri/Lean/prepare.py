"""Rebuild certificate B outside the source tree, retaining cached Lean work.

This program generates candidates for the kernel. The local digest file
is only a build cache. Neither it nor any C++ result proves a proposition.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OUT = HERE / "Ratio/Generated"
SCRATCH = HERE.parent / ".scratch"
SOURCES = ["../component.hpp", "../mobile.hpp", "../layouts.py", "../mobile.txt",
           "layer_data.cpp", "wiring.py", "rate_columns.py", "layers.py",
           "prefixes.py", "obligations.py", "chain.py", "prepare.py"]
STAMP = OUT / "build.json"


def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            h.update(block)
    return h.hexdigest()


def scan(folder):
    return {p.name: digest(p) for p in sorted(folder.glob("*.lean"))}


def assemble(work):
    root = work / ".scratch/bound"
    cwd = work / "Lean"
    root.mkdir(parents=True, exist_ok=True)
    (cwd / "Ratio").mkdir(parents=True, exist_ok=True)
    print("Generating certificate B from the graph and layout catalog", flush=True)
    subprocess.run([os.getenv("CXX", "c++"), "-std=c++20", "-O3",
                    HERE / "layer_data.cpp", "-o", work / "exportB"], check=True)
    with (work / "mobile-catalog").open("w") as f:
        subprocess.run([sys.executable, "-B", HERE.parent / "layouts.py"],
                       stdout=f, check=True)
    subprocess.run([work / "exportB", work / "mobile-catalog"], cwd=root, check=True)
    generate(cwd)


def generate(cwd):
    for script in ("layers.py", "prefixes.py", "obligations.py", "chain.py"):
        subprocess.run([sys.executable, "-B", HERE / script], cwd=cwd, check=True)


def install(work, sources, old):
    folder = work / "Lean/Ratio/Generated"
    built = scan(folder)
    if "Chain71.lean" not in built:
        raise RuntimeError("incomplete proof generation")
    OUT.mkdir(parents=True, exist_ok=True)
    for name, key in built.items():
        if old.get(name) != key:
            (folder / name).replace(OUT / name)
    if extras := old.keys() - built.keys():
        raise RuntimeError(f"unexpected modules in {OUT}: {sorted(extras)}")
    STAMP.write_text(json.dumps([sources, built], indent=2) + "\n")
    print(f"Prepared {len(built)} certificate modules", flush=True)


def main():
    sources = {n: digest(HERE / n) for n in SOURCES}
    old = scan(OUT)
    if old and STAMP.exists() and json.loads(STAMP.read_text()) == [sources, old]:
        print(f"Reusing {len(old)} generated modules", flush=True)
        return
    SCRATCH.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=SCRATCH) as td:
        work = Path(td)
        assemble(work)
        install(work, sources, old)


if __name__ == "__main__":
    main()
