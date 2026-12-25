"""Generate kernel-checkable FCC rows, with all flexible detours and payments.
The order is 723 shapes at phase zero, the same at phase one, then the
44 crossings in crossing_paths.json order.
"""

from collections import Counter, defaultdict
from strip_arcs import ROOT, records, witness, arcs, STEPS, diff, pixel
from strip_lanes import mask
from endpoint_bonus import payments


def make(rows):
    fees = payments()
    indices = {arc: i for i, (arc, _) in enumerate(records(rows))}
    groups = defaultdict(list)
    t = 1446
    for row in rows:
        p, j, m, l, h, r = row
        if m == -3:
            key = t
            t += 1
        else:
            key = p * 723 + j
        groups[key].append(row)
    assert sorted(groups) == list(range(1490))
    return [group(groups[k], fees, indices) for k in range(1490)]


def group(rows, fees, indices):
    h = rows[0][4]
    n = h[-1][2] + 1
    x, y = h[0][0], h[-1][0]
    cells = set(h)
    bar = {(i, 0, z) for i in range(3) for z in range(n)}
    assert bar <= cells
    E = mask(cells - bar)
    offers = defaultdict(list)
    need = Counter()
    for row in rows:
        p, j, m, l, H, r = row
        assert set(H) == cells and len(H) == len(h)
        assert (H[0], H[-1]) == ((x, 0, 0), (y, 0, n - 1))
        d = b = 0
        for k, (arc, _) in enumerate(arcs(row)):
            b += indices[arc] << (11 * k)
            if r[k] is None:
                digit = 1
            else:
                digit = 6
                if m < 0:
                    digit += int(arc[2])
                else:
                    for col, c in enumerate(fees[j, m, k]):
                        if c:
                            total = c + (1 if col else 2)
                            digit += total << (3 + 3 * col)
                            if l < 0 or bool(l >> k & 1) == bool(col):
                                point = r[k][col]
                                need[point] = max(need[point], total)
            d += digit << (12 * k)
        offers[d].append((l, b))
    tags = []
    for d, entries in sorted(offers.items()):
        paths = [b for _, b in sorted(entries, reverse=True)]
        tags.append((d, paths))
    donors = cells | {(i, 0, z) for i in range(3) for z in (-1, n)}
    costs = []
    for a, v in sorted(need.items()):
        near = sorted(
            pixel((i, j, z + 1)) for i, j, z in donors if diff(a, (i, j, z)) in STEPS
        )
        assert len(near) >= v
        costs.append((pixel(a), near[:v]))
    return (x, y, n, E), len(h) - 1, costs, tags


LIMIT = 72


def chunks(items, cost, bound):
    part = []
    total = 0
    for x in items:
        c = cost(x)
        if part and c + total > bound:
            yield part
            part = []
            total = 0
        part.append(x)
        total += c
    if part:
        yield part


def size(item):
    return sum(len(bs) for d, bs in item[1][-1])


def fields(batch):
    (x, y, n, E), k, fees, rows = batch
    return (
        f"⟨{x},{y},{n},0x{E:x}⟩,{k},["
        + ",".join(
            "(" + str(i) + ",[" + ",".join(map(str, ls)) + "])" for i, ls in fees
        )
        + "]"
    )


def rowlist(rows):
    return (
        "[\n"
        + ",\n".join(
            f"  ⟨0x{d:x},[" + ",".join(f"0x{b:x}" for b in bs) + "]⟩" for d, bs in rows
        )
        + "]"
    )


def batchlit(batch):
    return "⟨" + fields(batch) + "," + rowlist(batch[-1]) + "⟩"


def page(items):
    name = "part" + str(items[0][0])
    if sum(map(size, items)) <= LIMIT:
        yield f"def {name} : List Batch := [\n" + ",\n".join(
            batchlit(b) for k, b in items
        ) + "]"
        yield f"theorem {name}_ok : {name}.all Batch.ok = true := by decide +kernel\n"
        return
    assert len(items) == 1
    k, B = items[0]
    stem = f"base{k}"
    yield f"def {stem} : Batch := ⟨" + fields(B) + ",[]⟩"
    ns = []
    for j, rows in enumerate(chunks(B[-1], lambda x: len(x[1]), LIMIT)):
        a = f"list{k}_{j}"
        ns.append(a)
        yield f"def {a} : List Row := " + rowlist(rows)
        yield f"""theorem {a}_ok :
    {a}.all (Row.ok {stem}.panel {stem}.count (thresholds {stem}.donors)) = true := by
  decide +kernel
"""
    yield f"def {name} : List Batch := [{{ {stem} with rows :=\n    " + " ++\n    ".join(
        ns
    ) + " }]"
    yield f"""theorem {name}_ok : {name}.all Batch.ok = true := by
  rw [""" + name + """,List.all_cons,List.all_nil,Bool.and_true,Batch.ok]
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  change (""" + " ++ ".join(
        ns
    ) + f""").all
    (Row.ok {stem}.panel {stem}.count (thresholds {stem}.donors)) = true
  simp only [List.all_append,Bool.and_true,""" + ",\n    ".join(
        a + "_ok" for a in ns
    ) + "]\n"


def unite(name, parts):
    yield "def " + name + " : List Batch :=\n  " + " ++\n  ".join(parts) + "\n"
    if len(parts) == 1:
        yield f"theorem {name}_ok : {name}.all Batch.ok = true := {parts[0]}_ok"
    else:
        yield f"theorem {name}_ok : {name}.all Batch.ok = true := by"
        yield f"  simp only [{name},List.all_append,Bool.and_true," + ",\n    ".join(
            a + "_ok" for a in parts
        ) + "]"


def heading(imp):
    return f"""module

public import HP3D.{imp}

/-! FCC strip catalogue. Generated by tools/strip_rows.py. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
"""


def file(imp, pack):
    yield heading(imp)
    ns = []
    for part in chunks(pack, size, LIMIT):
        yield from page(part)
        ns.append(f"part{part[0][0]}")
    yield from unite(f"pages{pack[0][0]}", ns)
    yield "\nend HP3D.Profile.Runs.Strip.Detour.Library"


def catalog(imp, names):
    yield heading(imp)
    yield from unite("allRows", [names[k] for k in sorted(names)])
    yield """
theorem placed {b : Batch} (h : b ∈ allRows) {r : Row} (k : r ∈ b.rows) :
    Grants b.panel b.count r.terms :=
  Batch.grants (List.all_eq_true.mp allRows_ok _ h) k

end HP3D.Profile.Runs.Strip.Detour.Library"""


def modules(data):
    batches = list(enumerate(data))
    previous = "StripCatalog"
    names = {}
    for lo, hi in ((1446, 1490), (113, 723), (836, 1446), (0, 113), (723, 836)):
        for pack in chunks(batches[lo:hi], size, 1900):
            k = pack[0][0]
            name = "StripRows" + str(k)
            names[k] = "pages" + str(k)
            yield name, "\n".join(file(previous, pack)) + "\n"
            previous = name
    yield "StripLibrary", "\n".join(catalog(previous, names)) + "\n"


if __name__ == "__main__":
    data = make(list(witness()))
    for name, source in modules(data):
        (ROOT / f"Lean/HP3D/{name}.lean").write_text(source)
