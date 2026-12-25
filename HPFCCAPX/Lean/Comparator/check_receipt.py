#!/usr/bin/env python3
"""Check provenance against the archived run, optionally inspecting fresh exports too."""
import json
from pathlib import Path
import sys

from replay import AXIOMS, HERE, ROOT, TARGET, PIN, digest, output, require

ARCHIVE = HERE / "evidence"
VERDICTS = {"full": 0, "mismatch": 1, "placeholder": 1}
EXPECTED = {
    "full": ("con-ron kernel accepts the solution", "Lean default kernel accepts the solution",
             "Your solution is okay!"),
    "mismatch": ("Const does not match between challenge and target 'FCCSpec.contacts'",),
    "placeholder": ("Illegal axiom detected: 'sorryAx'",),
}


def read_record(base):
    record = json.loads((base / "receipt.json").read_text())
    require(record["exit_codes"] == VERDICTS, "incomplete run or wrong verdicts")
    require(record["lean"] == PIN, "wrong toolchain")
    require(record["manifest"] == digest(ROOT / "lake-manifest.json"), "Lake pins changed")
    require(record["library_tree"] == output("git", "rev-parse", "HEAD:HPFCCAPX/Lean/FccHP"),
            "proof tree differs from the certified revision")
    require(not output("git", "status", "--porcelain", "--", "FccHP"), "local proof edits")
    for name, h in record["inputs"].items():
        require(digest(HERE / name) == h, f"changed input {name}")
    for k, messages in EXPECTED.items():
        path = base / (k + ".log")
        require(digest(path) == record["logs"][k], f"changed log {k}")
        require(all(s in path.read_text() for s in messages), f"missing verdict for {k}")
    return record


def inventory(path, solution):
    # Lean 4.36 exports strings and numeric name components by parent index.
    # Read just the names and declaration headers, leaving proof checking to the kernels.
    names = {0: ""}
    axioms, theorems = set(), set()
    with path.open("rb") as data:
        for line in data:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                e = row.get("num") or row["str"]
                part = str(e.get("str", e.get("i")))
                names[row["in"]] = (names[e["pre"]] + "." + part).lstrip(".")
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                theorems.add(names[json.loads(line)["thm"]["name"]])
    require(TARGET in theorems, "missing target")
    if solution:
        require(axioms == set(AXIOMS), f"wrong solution axioms {axioms}")
        for thm in ("FccHP.apx_hard", "FccHP.fcc_certified", "FCCSpec.exact_check",
                    "FCCSpec.target", "FCCSpec.hard"):
            require(thm in theorems, f"missing {thm}")
    else:
        require(axioms == set(AXIOMS) | {"sorryAx"}, "unexpected question axioms")
        require("FccHP" not in names.values(), "question references the proof library")
    print(path.name, sorted(axioms))


def main():
    require(len(sys.argv) <= 2, "usage: check_receipt.py [fresh-run-directory]")
    saved = read_record(ARCHIVE)
    require(digest(ARCHIVE / "initial.log") ==
            "21532e090567eafaf530152cd01b19ac8649ab10e3562c0a2c1353222e74131a",
            "initial comparison log changed")
    print("Archived inputs, proof tree, logs and verdicts agree.")
    if len(sys.argv) == 2:
        base = Path(sys.argv[1]).resolve()
        fresh = read_record(base)
        for name in ("challenge.ndjson", "backbone.ndjson", "solution.ndjson"):
            require(digest(base / name) == fresh["exports"][name] == saved["exports"][name],
                    f"export differs from recorded run: {name}")
            inventory(base / name, name == "solution.ndjson")
        print("All three exports match byte for byte.")


if __name__ == "__main__":
    main()
