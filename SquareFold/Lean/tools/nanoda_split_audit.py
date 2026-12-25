"""Verify the two disjoint sets of kernel receipts. Only the default mode can certify."""

import argparse
from collections import Counter
from datetime import datetime
from hashlib import sha256
import struct

from nanoda_export import WORK, PROOF, MANIFEST, ROOTS, digest, require, save, source
from nanoda_audit import inputs, snapshot
from nanoda_prefix import COUNT, DIR, HEAD, HASH, SIZE
from nanoda_run import identity, hash_obj, inventory, STATEMENT
from nanoda_statement import STOCK_HASH
from nanoda_stream import FULL_HASH, FULL_SIZE
from nanoda_tail import TAIL, TOOL, split_inputs, read


def saved(d, info):
    n = info["declarations"]
    key = hash_obj(identity(info))
    pairs = [snapshot(p, key, n) for p in d.glob("checkpoint.[01].json")]
    require(pairs, "expected a durable checkpoint")
    latest, flags = max(pairs, key=lambda x: x[0]["generation"])
    for _, bits in pairs:
        require(all(x <= y for x, y in zip(bits, flags)), "progress decreased")
    return latest, flags


def progress():
    for d, offset in [(DIR, 0), (TAIL, COUNT)]:
        if not (d / "inventory.json").exists():
            print(d.name, "pending")
            continue
        i = read(d / "inventory.json")
        if not list(d.glob("checkpoint.[01].json")):
            print(d.name, "no saved checks yet")
            continue
        latest, bits = saved(d, i)
        require(not any(bits[:offset]), "overlap")
        print(
            d.name, latest["checked"], "of", len(bits) - offset, "saved", latest["time"]
        )


def phase(d, info, ids, offset):
    """Match the checked slots to the plan, trace and controller receipt for one phase."""
    n = len(ids)
    latest, flags = saved(d, info)
    v = read(d / "accepted.json")
    require(
        v["identity"] == identity(info) and v["checker_exit"] == 0,
        "checker identity or exit",
    )
    require(v["checkpoints"] == latest["generation"], "receipt generation")
    require(
        len(flags) == n and not any(flags[:offset]) and all(flags[offset:]),
        "incomplete or overlapping phase",
    )
    require(
        datetime.fromisoformat(v["finished"]) >= datetime.fromisoformat(v["started"]),
        "times",
    )
    plan = (d / "plan.bin").read_bytes()
    require([x for x, _ in struct.iter_unpack(">IB", plan)] == ids, "plan order")
    bits = plan[4::5]
    require(set(bits) <= {0, 1} and all(bits[:offset]), "invalid plan")
    old = sum(bits[offset:])
    require(
        v["previous"] == old
        and v["checked_here"] + old == n - offset == latest["checked"],
        "resume coverage",
    )
    earlier = set()
    current = Counter()
    seen = False
    for line in (d / "checker.log").read_text().splitlines():
        if line.endswith("+00:00"):
            require(not seen, "unexpected invocation after final check")
            seen = line == v["started"]
        elif line.startswith("begin "):
            _, worker, slot, ms = line.split()
            idx = int(slot)
            require(offset <= idx < n and int(ms) >= 0, "out-of-range trace")
            if seen:
                require(0 <= int(worker) < v["workers"], "worker")
                current[idx] += 1
            else:
                earlier.add(idx)
    require(
        seen and current == Counter(j for j in range(offset, n) if not bits[j]),
        "last worker schedule",
    )
    require(
        all(j in earlier for j in range(offset, n) if bits[j]), "untraced resumed work"
    )
    delivery = read(d / "delivery.json")
    require(delivery.pop("key") == hash_obj(identity(info)), "delivery identity")
    if offset:
        require(
            delivery
            == v["delivery"]
            == dict(bytes=FULL_SIZE, sha256=FULL_HASH, prefix_bytes_compared=SIZE),
            "full delivery did not include the identical prefix",
        )
        require(
            v["tail_checked"] == n - offset and v["prefix_checked"] == offset,
            "tail count",
        )
    else:
        require(
            delivery["bytes"] == v["delivered_bytes"] == SIZE
            and delivery["sha256"] == v["delivered_sha256"] == HASH
            and v["total_checked"] == COUNT,
            "prefix delivery",
        )
    stats = {
        k: v[k]
        for k in (
            "started",
            "finished",
            "workers",
            "previous",
            "checked_here",
            "checker_exit",
            "checkpoints",
        )
    }
    stats.update(
        checked=latest["checked"],
        offset=offset,
        flags_sha256=sha256(flags).hexdigest(),
        delivery=delivery,
        identity_key=latest["key"],
    )
    return flags, stats


def combine(first, last):
    require(len(first) == COUNT and len(last) > COUNT, "wrong lengths")
    coverage = first + bytes(len(last) - COUNT)
    require(
        all(x + y == 1 for x, y in zip(coverage, last, strict=True)),
        "overlap or omission",
    )


def audit():
    record = inputs()
    info, ids, links = inventory(PROOF)
    require(info == record["identity"]["export"], "fresh inventory differs")
    _, staged = split_inputs(info, ids, links)
    require(staged == read(TAIL / "inventory.json"), "tail inputs")
    small, initial, _ = inventory(HEAD, False)
    require(
        initial == ids[:COUNT] and small == read(DIR / "inventory.json"),
        "initial order",
    )
    a, first = phase(DIR, small, initial, 0)
    b, last = phase(TAIL, staged, ids, COUNT)
    combine(a, b)
    require(
        sum(b[i] for i in links) == len(set(links)) == info["links"],
        "missing table links",
    )
    require(
        all(
            a[i] if i < COUNT else b[i]
            for i in [v["slot"] for v in info["roots"].values()]
        ),
        "root missing",
    )
    tests = read(WORK / "split-controls.json")
    require(
        tests["controller_sha256"] == digest(TOOL)
        and tests["binary_sha256"] == record["identity"]["binary_sha256"]
        and tests["prefix"] == 14
        and tests["remaining"] == 1
        and set(tests["rejected"])
        == {
            "incomplete prefix",
            "overlap",
            "different prefix bytes",
            "ill-typed final proof",
            "omitted final check",
        },
        "split controls",
    )
    statement = read(WORK / "statement.json")
    require(
        statement["transport_sha256"] == info["sha256"]
        and statement["statement_sha256"] == STOCK_HASH
        and statement["theorem"] == ROOTS[-1]
        and statement["statement"] == STATEMENT
        and statement["matched_declarations"] == 3869
        and statement["matched_expressions"] == 236883,
        "statement comparison",
    )
    controls = read(WORK / "statement-controls.json")
    require(
        controls["statement_sha256"] == STOCK_HASH
        and controls["binder_renaming_passed"]
        and controls["rejected"] == {"numerator": 1, "denominator": 1, "rounding": 1},
        "statement tests",
    )
    dec = read(WORK / "decimal.json")
    require(
        dec["transport_sha256"] == info["sha256"]
        and dec["decimal_sha256"] == FULL_HASH
        and dec["bytes"] == FULL_SIZE
        and dec["converted"] == 273497,
        "decimal reconstruction",
    )
    require(
        source() == record["manifest"]["sources_sha256"]
        and read(MANIFEST) == record["manifest"]
        and identity(info) == record["identity"],
        "inputs changed",
    )
    result = dict(
        input_key=record["checkpoint_key"],
        theorem=ROOTS[-1],
        statement=STATEMENT,
        axioms=info["axioms"],
        declarations=len(ids),
        links=len(links),
        prefix=first,
        tail=last,
        split_controls=tests,
        controllers={k: v for k, v in staged.items() if k not in info},
        statement_comparison=statement,
        decimal=dec,
    )
    save(WORK / "split-audited.json", result)
    print("ACCEPTED", ROOTS[-1], len(ids), "declarations with disjoint coverage")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--progress", action="store_true")
    if p.parse_args().progress:
        progress()
    else:
        audit()
