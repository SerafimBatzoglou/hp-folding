"""Compare every declaration of the public specification to an unmodified Lean export.

Map names, levels and expressions to indices in the small stock export. A
production record gets the index of a reference record only on structural
equality up to Lean's binder conventions after its children have matched. -1 has no reference counterpart.
"""

from array import array
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess as sp

from nanoda_export import LEAN, PROOF, WORK, ROOTS, digest, require, save
from nanoda_run import STATEMENT, inventory, stream

STOCK = WORK / "statement.ndjson"
STOCK_HASH = "69c394208ae6e2bd6d01d09fcd6071f33c42ec2b18e80d3ca9f953b2a4f3236a"


def reference():
    root = Path(
        sp.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    )
    exe = root / "bin/leanexport"
    if not STOCK.exists():
        env = dict(
            os.environ,
            LEAN_SYSROOT=str(root),
            LEAN_NUM_THREADS="1",
            TMPDIR=str(WORK),
            PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
        )
        env["LEAN_PATH"] = sp.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], env=env, text=True, cwd=LEAN
        ).strip()
        part = STOCK.with_suffix(".part")
        with part.open("wb") as f:
            sp.run(
                [exe, "SquareFold.PublicStatement", "--", STATEMENT],
                env=env,
                cwd=LEAN,
                stdout=f,
                check=True,
            )
        part.replace(STOCK)
    require(digest(STOCK) == STOCK_HASH, "stock statement changed")
    return digest(exe)


def read(path, tables, reference_pass, theorem_type=None):
    # Lean NDJSON 3.1.0. Anonymous and level zero are implicit. Expressions start at zero.
    names, levels, exprs = array("i", [0]), array("i", [0]), array("i")
    matches = Counter()
    target = None
    typ = None
    h = sha256()
    binders = tables.setdefault("binders", {})
    different_names = different_annotations = 0

    def record(which, idx, obj):
        table = tables[which]
        if reference_pass:
            require(obj not in table, "nonunique stock record")
            table[obj] = idx
            return idx
        return table.get(obj, -1)

    def fields(d):
        # Preserve safety, reduction hints, global names and all logical fields.
        def subst(k, v):
            if k in ("name", "typeName", "ctor", "induct", "param", "pre"):
                return names[v]
            if k in ("all", "levelParams") or (
                k == "ctors" and v and isinstance(v[0], int)
            ):
                return tuple(names[i] for i in v)
            if k in ("struct", "arg", "fn", "type", "body", "rhs", "value"):
                return exprs[v]
            if k == "us":
                return tuple(levels[i] for i in v)
            if isinstance(v, dict):
                return fields(v)
            if isinstance(v, list):
                return tuple(fields(x) for x in v)
            return v

        return tuple((k, subst(k, v)) for k, v in sorted(d.items()))

    with stream(path) as f:
        for line in f:
            h.update(line)
            # All literals in the stock statement fit in fewer than 36 bytes per record.
            if (
                len(line) > 128
                and line.startswith(b'{"ie":')
                and b',"natVal":"' in line[:60]
            ):
                require(
                    not reference_pass
                    and int(line[6 : line.index(b",")]) == len(exprs),
                    "large literal",
                )
                exprs.append(-1)
                continue
            obj = json.loads(line)
            if "in" in obj:
                idx = obj.pop("in")
                require(idx == len(names), "name sequence")
                names.append(record("in", idx, fields(obj)))
            elif "il" in obj:
                idx = obj.pop("il")
                require(idx == len(levels), "level sequence")
                ((kind, v),) = obj.items()
                if kind == "succ":
                    key = levels[v]
                elif kind == "param":
                    key = names[v]
                else:
                    require(kind in ("max", "imax"), "level")
                    key = tuple(levels[x] for x in v)
                levels.append(record("il", idx, (kind, key)))
            elif "ie" in obj:
                idx = obj.pop("ie")
                require(idx == len(exprs), "expression sequence")
                ((kind, v),) = obj.items()
                if kind == "app":
                    require(len(v) == 2, "application")
                    key = (exprs[v["fn"]], exprs[v["arg"]])
                elif kind == "sort":
                    key = levels[v]
                elif kind in ("natVal", "strVal", "bvar"):
                    key = v
                else:
                    require(
                        kind in ("const", "lam", "forallE", "letE", "proj"),
                        "unknown expression",
                    )
                    if kind in ("lam", "forallE", "letE"):
                        # The writer memoizes with BEq Expr = Expr.eqv. Bound
                        # variables use de Bruijn indices. The first occurrence
                        # supplies the binder's label and implicitness.
                        label = names[v.pop("name")]
                        annotation = v.pop("binderInfo", None)
                    key = fields(v)
                if idx == theorem_type:
                    require(kind == "const" and v["us"] == [], "unexpected root type")
                    typ = names[v["name"]]
                matched = record("ie", idx, (kind, key))
                if matched != -1 and kind in ("lam", "forallE", "letE"):
                    if reference_pass:
                        binders[matched] = label, annotation
                    else:
                        original, info = binders[matched]
                        different_names += original != label
                        different_annotations += info != annotation
                exprs.append(matched)
            elif "meta" not in obj:
                ((kind, d),) = obj.items()
                key = (kind, fields(d))
                if reference_pass:
                    matches[key] += 1
                    target = d.get("name")
                elif key in tables["declarations"]:
                    matches[key] += 1
    tables["different_names"] = different_names
    tables["different_annotations"] = different_annotations
    return h.hexdigest(), matches, target, typ


def audit():
    exe_hash = reference()
    info = json.loads((WORK / "inventory.json").read_text())
    target = info["roots"][ROOTS[-1]]["type"]
    tables = {k: {} for k in ("in", "il", "ie")}
    ref, counts, anchor, _ = read(STOCK, tables, True)
    require(ref == STOCK_HASH and anchor is not None, "stock input")
    tables["declarations"] = counts
    actual, found, _, typ = read(PROOF, tables, False, target)
    require(actual == info["sha256"], "wrong transport hash")
    if counts != found:
        missing = counts - found
        raise ValueError(
            (len(missing), str(next(iter(missing), None))[:250], len(found - counts))
        )
    require(typ == anchor, "main theorem does not state the original proposition")
    n = inventory(STOCK, False)[0]["declarations"]
    require(n == 3869, "statement closure")
    result = dict(
        leanexport_sha256=exe_hash,
        statement_sha256=ref,
        transport_sha256=actual,
        theorem=ROOTS[-1],
        statement=STATEMENT,
        matched_declarations=n,
        matched_records=sum(found.values()),
        matched_expressions=len(tables["ie"]),
        different_binder_names=tables["different_names"],
        different_binder_annotations=tables["different_annotations"],
    )
    save(WORK / "statement.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    audit()
