"""Cross-check a local run after verifying its receipt against the archived result.

The format checks supplement the kernel verdicts. They do not type-check proof terms.
"""
import json
from pathlib import Path
import sys

from verify import AXIOMS, HERE, ROOT, ROOTS, require, sha, source_digest

ORIGINAL = {"CubicHP.Machine.unrestricted_cubic_hp_apx_hard",
            "CubicHP.Machine.unrestricted_cubic_hp_certificate",
            "CubicHP.Machine.unrestricted_walk_transfer"}


def inventory(path, solution):
    names = {0: ""}
    axioms, thms = set(), set()
    with path.open("rb") as rows:
        meta = json.loads(next(rows))["meta"]
        require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.36.0",
                "wrong exporter or Lean version")
        for row in rows:
            record = json.loads(row)
            if "in" in record:
                seg = record.get("str", record.get("num"))
                ident = record["in"]
                require(ident not in names, "duplicate name index")
                names[ident] = (names[seg["pre"]] + "." + str(seg.get("str", seg.get("i")))).lstrip(".")
            for key, found in (("axiom", axioms), ("thm", thms)):
                if key in record:
                    name = names[record[key]["name"]]
                    require(name not in found, "duplicate " + name)
                    found.add(name)
    require(set(ROOTS) <= thms, "missing target")
    if solution:
        require(axioms == set(AXIOMS) and ORIGINAL <= thms, "wrong solution roots or axioms")
        require("sorryAx" not in names.values(), "unexpected proof hole")
    else:
        require(axioms == set(AXIOMS) | {"sorryAx"}, "unexpected challenge assumptions")
        require(not any(n.split(".", 1)[0] in {"CubicHP", "NPComplete"} for n in names.values()),
                "challenge unexpectedly depends on the solution or the complexity library")
    return {"theorem_records": len(thms), "axioms": sorted(axioms), "sha256": sha(path)}


def audit(work, reference):
    result = json.loads((work / "receipt.json").read_text())
    pinned = json.loads(reference.read_text())
    for key in ("exports", "theorems", "permitted_axioms", "controls", "input_sha256", "source_digest"):
        require(result[key] == pinned[key], "run differs from recorded " + key)
    require(source_digest() == result["source_digest"], "changed local Lean sources")
    for f, digest in result["input_sha256"].items():
        require(sha(ROOT / f) == digest, "changed input " + f)
    for f, info in result["exports"].items():
        path = work / (f + ".ndjson")
        require(path.stat().st_size == info["bytes"] and sha(path) == info["sha256"],
                "export differs from receipt " + f)
    for label in ("probe_acceptance", "comparator"):
        info = result[label]
        require(info["exit"] == 0 and info["kernels"] == pinned[label]["kernels"], label)
        require(sha(work / (label + ".log")) == info["log_sha256"], "changed log " + label)
    for f in ("Challenge", "Solution"):
        print(f, json.dumps(inventory(work / (f + ".ndjson"), f == "Solution"), sort_keys=True))


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: python3 -B Review/audit_exports.py OUTPUT_DIRECTORY")
    audit(Path(sys.argv[1]), HERE / "results/receipt.json")
