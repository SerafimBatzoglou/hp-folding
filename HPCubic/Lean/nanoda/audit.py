"""Check the exact formula, coverage, controls and Nanoda completion receipt.

Run nanoda/Expected.lean first. The --progress option never announces success.
"""
import argparse
import json
from pathlib import Path
from hashlib import sha256

from nanoda_export import WORK, PROOF, MANIFEST, ROOTS, source, require, digest
from nanoda_run import PAIR, EXTRA, TRIAL, GRAPH, Progress, inventory, identity, BIN, save

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def formula(info):
    # The theorem types occur early, within the exported against_optimum equivalence.
    # Rebuild the expression trees independently of both pretty printers.
    expr, names, defs = {}, [""], {}
    last = max(d["type"] for d in info["roots"].values())
    recursors = set()
    with PROOF.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                item = row.get("str", row.get("num"))
                names.append((names[item["pre"]]+"." if item["pre"] else "") +
                             str(item.get("str", item.get("i"))))
            elif line.startswith(b'{"inductive":'):
                recursors.update(names[r["name"]] for r in json.loads(line)["inductive"]["recs"])
            elif len(expr) <= last+1 or line.startswith(b'{"def":'):
                row = json.loads(line)
                if "def" in row:
                    d = row["def"]
                    defs[names[d["name"]]] = d["value"]
                if "ie" in row:
                    i = row.pop("ie")
                    if i <= last+1:
                        require(i not in expr, "duplicate expression")
                        expr[i] = row

    def tree(i):
        (kind, e), = expr[i].items()
        if kind == "app":
            return tree(e["fn"]), tree(e["arg"])
        if kind == "const":
            return names[e["name"]]
        if kind in ("lam", "forallE"):
            return kind, tree(e["type"]), tree(e["body"])
        if kind == "bvar":
            return e
        if kind == "natVal":
            return ("literal", e)
        raise ValueError((kind, e))

    def app(f, *args):
        for x in args:
            f = f, x
        return f

    def times(n, x):
        lit = "literal", str(n)
        val = app("OfNat.ofNat", "Nat", lit, app("instOfNatNat", lit))
        mul = app("instHMul", "Nat", "instMulNat")
        return app("HMul.hMul", "Nat", "Nat", "Nat", mul, val, x)

    def ratio(lhs, rhs):
        return app("LE.le", "Nat", "instLENat", times(199, lhs), times(500, rhs))

    word, fold, score = "CubicHP.Word", "CubicHP.Fold", "CubicHP.Fold.score"
    solver = "forallE", word, (fold, 0)
    bits = "List", "Bool"
    io = "lam", word, app("CubicHP.Ratio.output", 0, (1, 0))
    machine = app("NPComplete.CookLevin.TM0ComputableInPolyTime", word, bits, "Bool",
                  "Bool.fintype", "CubicHP.Ratio.letters", ("id", bits), io)
    timed = "CubicHP.Ratio.Timed"
    require(tree(defs[word]) == ("List", "CubicHP.Letter"), "wrong words")
    require(tree(defs[timed]) == ("lam", solver, ("Nonempty", machine)), "wrong machine")

    def statement(body):
        return app("Exists", solver, ("lam", solver,
                   app("And", (timed, 0), ("forallE", word, body))))

    optimum = statement(ratio(("CubicHP.optimum", 0), app(score, 0, (1, 0))))
    target = statement(("forallE", (fold, 0), ratio(app(score, 1, 0), app(score, 1, (2, 1)))))
    require(tree(info["roots"][ROOTS[0]]["type"]) == optimum, "wrong optimum statement")
    require(tree(info["roots"][PAIR]["type"]) == "CubicHP.Ratio.Target", "wrong target")
    require(tree(defs["CubicHP.Ratio.Target"]) == target, "wrong competitor statement")
    return recursors


def audit(progress):
    manifest = read(MANIFEST)
    require(manifest["sources_sha256"] == source() and manifest["exporter_exit"] == 0,
            "source identity or export failure")
    info, ids, graph = inventory(PROOF)
    require(info == read(WORK / "inventory.json") and
            all(info[k] == manifest[k] for k in ("sha256", "bytes")), "export identity")
    recursors = formula(info)
    names = (WORK / "order.txt").read_text().splitlines()
    kernel = (WORK / "kernel.txt").read_text().splitlines()
    require(len(kernel) == len(set(kernel)) == 31077, "kernel dependency count")
    require(len(ids) == len(names) == len(set(names)) == 31651, "export coverage")
    require(set(kernel) <= set(names), "kernel declarations missing")
    extra = set(names)-set(kernel)
    require(extra <= recursors, "unexpected extra declarations")
    require(all(any(pattern.fullmatch(n) for n in kernel) for pattern in (GRAPH, TRIAL, EXTRA)),
            "missing certificate family")
    controls = read(WORK / "controls.json")
    require(controls["driver_sha256"] == digest(BIN) and
            controls["stock_sha256"] == digest(WORK / "lib/release/nanoda_bin") and
            controls["survived_kill"] + controls["verified_after_restart"] ==
            controls["test_declarations"] and controls["survived_kill"] == 3 and
            set(controls["rejected"]) == {"invalid proof", "extra axiom", "changed export",
                                         "reordered plan", "damaged checkpoint"}, "controls")
    state = Progress(WORK, info, graph)
    summary = dict(kernel_declarations=len(kernel), exported=len(names),
                   additional_recursors=len(extra), formulas=["all competitors", "optimum", "time"],
                   kernel_names_sha256=sha256("\n".join(sorted(kernel)).encode()).hexdigest(),
                   export_sha256=info["sha256"], checkpoints=state.generation,
                   checked=state.count, graph_checked=sum(state.done[i] for i in graph))
    if progress:
        print("Progress only", json.dumps(summary, indent=2))
        return
    v = read(WORK / "accepted.json")
    require(v["identity"] == identity(info) and v["controls"] == controls and
            v["manifest"] == manifest and v["checker_exit"] == 0 and
            v["delivered_sha256"] == info["sha256"] == digest(PROOF), "invalid receipt")
    require(state.count == len(ids) == v["total_checked"] == v["previous"] + v["checked_here"]
            and all(state.done) and state.generation == v["checkpoints"], "missing checks")
    report = dict(accepted=v, audit=summary, bitmap_sha256=sha256(state.done).hexdigest())
    save(WORK / "verified.json", report)
    print("Nanoda verification complete", json.dumps(summary, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--progress", action="store_true")
    audit(parser.parse_args().progress)
