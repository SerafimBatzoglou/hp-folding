"""Trace references from the main theorem independently of the six-root inventory.

Positive edges address expression indices plus one. Negative edges address
constant names in the export. Zero is unused. Keep the three possible children
in compact integer arrays so the full archive can be read in one pass.
"""

from array import array
from collections import Counter
from hashlib import sha256
import json
import struct

from nanoda_export import LEAN, WORK, PROOF, ROOTS, save, require
from nanoda_run import AX, QUOT, LINK, PLANS, STATEMENT, stream
from nanoda_prefix import COUNT


def trace():
    reference = json.loads((LEAN / "NANODA_INPUT.json").read_text())["identity"][
        "export"
    ]
    names = [""]
    declarations = {}
    kinds = {}
    e1, e2, e3 = (array("i") for _ in range(3))
    digest = sha256()
    # Reserved tokens for natural and string literal dependencies.
    nat, char, string = -2_000_000_001, -2_000_000_002, -2_000_000_003
    quot = []
    with stream(PROOF) as f:
        for line in f:
            digest.update(line)
            if (
                len(line) > 128
                and line.startswith(b'{"ie":')
                and b',"natVal":"' in line[:60]
            ):
                require(
                    int(line[6 : line.index(b",")]) == len(e1), "large literal index"
                )
                e1.append(nat)
                e2.append(0)
                e3.append(0)
                continue
            row = json.loads(line)
            if "in" in row:
                require(row["in"] == len(names), "name index")
                item = row.get("str", row.get("num"))
                parent = item["pre"]
                names.append(
                    (names[parent] + "." if parent else "")
                    + str(item.get("str", item.get("i")))
                )
            elif "ie" in row:
                i = row.pop("ie")
                require(i == len(e1), "expression index")
                ((tag, v),) = row.items()
                x = y = z = 0
                if tag == "const":
                    x = -v["name"]
                elif tag == "app":
                    x, y = v["fn"] + 1, v["arg"] + 1
                elif tag == "proj":
                    x, y = -v["typeName"], v["struct"] + 1
                elif tag in ("lam", "forallE", "letE"):
                    x, y = v["type"] + 1, v["body"] + 1
                    if tag == "letE":
                        z = v["value"] + 1
                elif tag == "natVal":
                    x = nat
                elif tag == "strVal":
                    x, y = char, string
                else:
                    require(tag in ("sort", "bvar"), tag)
                require(max(x, y, z) <= i, "forward expression reference")
                e1.append(x)
                e2.append(y)
                e3.append(z)
            elif "meta" not in row and "il" not in row:
                ((kind, d),) = row.items()
                # An inductive block is one kernel package, including constructors,
                # recursors and the right-hand sides of all reduction rules.
                group = (
                    d["types"] + d["ctors"] + d["recs"] if kind == "inductive" else [d]
                )
                edges = [-a["name"] for a in group] if kind == "inductive" else []
                for a in group:
                    edges.append(a["type"] + 1)
                    if kind in ("thm", "def", "opaque"):
                        edges.append(a["value"] + 1)
                    for rule in a.get("rules", []):
                        edges.extend([-rule["ctor"], rule["rhs"] + 1])
                for a in group:
                    idx = a["name"]
                    require(
                        idx not in declarations and 0 < idx < len(names),
                        "declaration name",
                    )
                    declarations[idx] = edges
                    kinds[idx] = kind
                    if kind == "quot":
                        quot.append(idx)
    require(digest.hexdigest() == reference["sha256"], "wrong export")
    require(
        len(declarations) == reference["declarations"] and len(names) < -nat,
        "input size",
    )
    order = sha256()
    for idx in declarations:
        order.update(struct.pack(">I", idx))
    require(order.hexdigest() == reference["order_sha256"], "order mismatch")
    roots = set(ROOTS + [STATEMENT, "Nat", "Eq", "Char.ofNat", "String.ofList", *QUOT])
    ids = {names[idx]: idx for idx in declarations if names[idx] in roots}
    require(
        len(ids) == sum(names[idx] in roots for idx in declarations), "ambiguous anchor"
    )
    require({names[idx] for idx in quot} == set(QUOT), "quotient package")
    for idx in quot:
        declarations[idx].extend([-j for j in quot] + [-ids["Eq"]])
    literals = {nat: "Nat", char: "Char.ofNat", string: "String.ofList"}

    def walk(seeds):
        seen = set()
        used = bytearray(len(e1))
        pending = [-i for i in seeds]
        while pending:
            edge = pending.pop()
            if edge < 0:
                c = ids[literals[edge]] if edge in literals else -edge
                if c not in seen:
                    require(c in declarations, ("missing constant", c))
                    seen.add(c)
                    pending.extend(declarations[c])
            elif edge and not used[edge - 1]:
                j = edge - 1
                used[j] = 1
                if e1[j]:
                    pending.append(e1[j])
                if e2[j]:
                    pending.append(e2[j])
                if e3[j]:
                    pending.append(e3[j])
        return seen

    target = ROOTS[-1]
    main = walk([ids[target]])
    all_six = walk([ids[r] for r in ROOTS])
    spec = walk([ids[STATEMENT]])
    initial = list(declarations)[:COUNT]
    require(walk(initial) == set(initial), "first stage is not closed")
    require(all_six == set(declarations), "declarations outside six-root closure")
    require(len(spec) == 3869 and spec <= main, "public statement dependencies")
    axioms = sorted(names[c] for c in main if kinds[c] == "axiom")
    require(axioms == AX, "main axioms")
    links = Counter(
        m[1] for c in main if (m := LINK.fullmatch(names[c])) and m[1] in PLANS
    )
    require(dict(links) == PLANS, "missing link in main theorem")
    flags = bytes(c in main for c in declarations)
    result = dict(
        theorem=target,
        transport_sha256=digest.hexdigest(),
        order_sha256=order.hexdigest(),
        expressions=len(e1),
        main_including_root=len(main),
        proper_dependencies=len(main) - 1,
        main_prefix=sum(flags[:COUNT]),
        main_tail=sum(flags[COUNT:]),
        main_flags_sha256=sha256(flags).hexdigest(),
        axioms=axioms,
        public_specification=len(spec),
        six_root_union=len(all_six),
        additional_for_companions=len(all_six - main),
        main_table_links=dict(links),
        roots_reached=[r for r in ROOTS if ids[r] in main],
        closed_prefix=COUNT,
    )
    print(json.dumps(result, indent=2), flush=True)
    save(WORK / "closure.json", result)


if __name__ == "__main__":
    trace()
