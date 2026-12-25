"""Collect compact evidence from the replay outputs. See README.md."""
import json

from replay import AXIOMS, BIN, HERE, OUT, PREFIX, THEOREM, check_export, sha, write_json


def require(ok, description):
    if not ok:
        raise SystemExit("Unexpected " + description)


def inventory(stream, solution):
    # Read only name, theorem and axiom records for this supplemental check.
    # The three kernels consume the complete stream.
    names, axioms, theorems = {0: ""}, set(), set()
    with stream.open("rb") as f:
        meta = json.loads(next(f))["meta"]
        for row in f:
            if row.startswith(b'{"in":'):
                d = json.loads(row)
                v = d.get("str", d.get("num"))
                suffix = v["str"] if "str" in v else str(v["i"])
                prefix = names[v["pre"]]
                names[d["in"]] = prefix + "." + suffix if prefix else suffix
            elif row.startswith(b'{"thm":'):
                theorems.add(names[json.loads(row)["thm"]["name"]])
            elif row.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(row)["axiom"]["name"]])
    expected = {THEOREM}
    if solution:
        expected.update({"Scope.explicit", "SquareHP.square_hp_apx_hard",
                         "SquareHP.square_hp_reduction", "SquareHP.Binary.IO.list_programs"})
    else:
        require(not any(n in {"Scope", "SquareHP", "CubicHP"} for n in names.values()),
                "HP namespace in challenge")
    require(expected <= theorems, "missing theorem " + str(expected - theorems))
    require(axioms == set(AXIOMS + ([] if solution else ["sorryAx"])), "axioms " + str(axioms))
    return dict(bytes=stream.stat().st_size, metadata=meta, axioms=sorted(axioms),
                witnessed_theorems=sorted(expected))


def record():
    exports = check_export()
    data = json.loads((OUT / "inputs.json").read_text())
    review = json.loads((OUT / "review.json").read_text())
    require(review == dict(exports=exports, review=sha(HERE / "Review.lean")), "review")
    data["sources"]["Validation/Review.lean"] = review["review"]
    data["streams"] = {n: inventory(OUT / f"{n}.ndjson", n == "solution") for n in exports}
    tools = [BIN / n for n in ["lean", "lake", "leanexport", "leanchecker", "con-ron", "con-leche"]]
    tools.extend(sorted((PREFIX / "lib/lean").glob("*shared*.dylib")))
    data["tool_sha256"] = {str(p.relative_to(PREFIX)): sha(p) for p in tools}
    data["runs"] = {}
    for name in ("judge", "leche", "placeholder", "weaker",
                 "backbone", "ratio", "timing", "source"):
        result = json.loads((OUT / f"{name}.json").read_text())
        log = OUT / f"{name}.log"
        require(result["log"] == sha(log), f"{name} log")
        require(result["exit"] == (0 if name in {"judge", "leche"} else 1), f"{name} exit")
        require(result["solution"] == exports["challenge" if name == "placeholder" else "solution"],
                f"{name} solution stream")
        if name in {"judge", "placeholder"}:
            require(result["challenge"] == exports["challenge"], f"{name} question")
        elif name != "leche":
            require(result["challenge"] == sha(OUT / f"{name}.ndjson") != exports["challenge"],
                    f"{name} mutation")
        result["output"] = log.read_text().splitlines()
        data["runs"][name] = result
    dest = OUT / "evidence.json"
    write_json(dest, data)
    print(dest)


if __name__ == "__main__":
    record()
