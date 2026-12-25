"""Audit the live progress or require a complete replay and fresh export inventory."""

import argparse
from collections import Counter
from datetime import datetime
from hashlib import sha256
import json
import struct
import zlib

from nanoda_export import (
    LEAN,
    MANIFEST,
    PROOF,
    ROOTS,
    WORK,
    digest,
    require,
    save,
    source,
)
from nanoda_run import AX, FINAL, PLANS, hash_obj, identity, inventory
from nanoda_statement import STOCK_HASH, STATEMENT


def read(name):
    return json.loads((WORK / name).read_text())


def snapshot(path, key, count):
    data = read(path)
    require(
        data.pop("checksum") == hash_obj(data) and data["key"] == key,
        "checkpoint identity",
    )
    flags = zlib.decompress(bytes.fromhex(data.pop("flags")))
    require(
        len(flags) == data["total"] == count and set(flags) <= {0, 1},
        "bitmap length or values",
    )
    require(sum(flags) == data["checked"], "miscount")
    require(0 <= data["links_checked"] <= sum(PLANS.values()), "link count")
    return data, flags


def inputs():
    manifest = read(MANIFEST)
    info = read("inventory.json")
    ident = identity(info)
    reference = json.loads((LEAN / "NANODA_INPUT.json").read_text())
    # Rebuilding a local binary, recompressing or repeating a timed pilot
    # can change machine-specific fields. Pin the source and full logical input.
    require(
        manifest["sources_sha256"] == reference["manifest"]["sources_sha256"],
        "proof tree",
    )
    require(
        all(
            ident[k] == reference["identity"][k]
            for k in (
                "config_sha256",
                "nanoda_rev",
                "driver_sha256",
                "supervisor_sha256",
                "helper_sha256",
            )
        ),
        "checker inputs",
    )
    expected = reference["identity"]["export"]
    require(
        set(info) == set(expected)
        and all(info[k] == expected[k] for k in expected if k != "compressed_sha256"),
        "published export mismatch",
    )
    for filename, field in (
        ("nanoda_nat.c", "nat_sha256"),
        ("nanoda_transport.sh", "generator_sha256"),
    ):
        require(
            digest(LEAN / "tools" / filename)
            == manifest[field]
            == reference["manifest"][field],
            filename,
        )
    require(
        source() == manifest["sources_sha256"] and manifest["roots"] == ROOTS,
        "source changed",
    )
    require(manifest["exporter_exit"] == manifest["zstd_exit"] == 0, "export exit")
    require(
        all(manifest[k] == info[k] for k in ("sha256", "bytes", "compressed_sha256")),
        "inventory hash",
    )
    require(PROOF.stat().st_size == manifest["compressed_bytes"], "compressed size")
    require(
        info["axioms"] == AX
        and info["tables"] == PLANS
        and info["links"] == sum(PLANS.values()),
        "scope",
    )
    require(set(info["roots"]) == set(ROOTS + FINAL), "theorems")
    require(info["roots"][ROOTS[-1]]["slot"] == info["declarations"] - 1, "final root")
    ctrl, pilot = read("controls.json"), read("pilot.json")
    require(
        ctrl["driver_sha256"] == ident["binary_sha256"]
        and ctrl["stock_sha256"] == pilot["stock_sha256"],
        "test binaries",
    )
    require(
        pilot["store_sha256"] == manifest["store_sha256"]
        and pilot["leanexport_sha256"] == manifest["leanexport_sha256"],
        "exporters",
    )
    require(
        pilot["changed_bit_rejected"]
        and pilot["malformed_nat_rejected"]
        and pilot["stock_output"][-1] == "Checked 7537 declarations with no errors",
        "stock controls",
    )
    require(
        pilot["bytes"] == 35733839
        and pilot["sha256"]
        == "726c3ef2227033c2cc4596bce91a19446983bd224289395bf2ebf1b02c626190",
        "leaf export",
    )
    replay = pilot["replay"]
    require(
        replay["checker_exit"] == 0
        and replay["previous"] == 0
        and replay["checked_here"] == 7818,
        "batch pilot",
    )
    require(
        all(v == replay["identity"][k] for k, v in ident.items() if k != "export"),
        "pilot identity",
    )
    require(
        ctrl["survived_kill"] == 3
        and ctrl["verified_after_restart"] == 11
        and set(ctrl["rejected"])
        == {
            "invalid proof",
            "extra axiom",
            "changed export",
            "reordered plan",
            "damaged checkpoint",
        },
        "controls",
    )
    return dict(
        identity=ident,
        manifest=manifest,
        checkpoint_key=hash_obj(ident),
        controls=ctrl,
        pilot=pilot,
    )


def history(plan, key, delivery):
    """Reconcile saved interrupted attempts with the exact plan used on restart."""
    count = len(plan) // 5
    before = bytes(count)
    prior = []
    for d in sorted(WORK.glob("run[0-9][0-9]")):
        prior_plan = bytearray(plan)
        prior_plan[4::5] = before
        require((d / "plan.bin").read_bytes() == prior_plan, "earlier plan")
        require(read(d / "delivery.json") == delivery, "earlier delivery")
        data, bits = max(
            (snapshot(p, key, count) for p in d.glob("checkpoint.[01].json")),
            key=lambda pair: pair[0]["generation"],
        )
        require(all(x <= y for x, y in zip(before, bits)), "non-monotone restart")
        # The trace is cumulative. Keep the last invocation in each saved copy.
        begun = Counter()
        for line in (d / "checker.log").read_text().splitlines():
            if line.endswith("+00:00"):
                started = line
                begun.clear()
            elif line.startswith("begin "):
                begun[int(line.split()[2])] += 1
        require(
            all(0 <= i < count and not before[i] and n == 1 for i, n in begun.items()),
            "earlier worker order",
        )
        require(
            all(i in begun for i, (x, y) in enumerate(zip(before, bits)) if y > x),
            "untraced success",
        )
        prior.append(
            dict(
                started=started,
                checkpoint=data,
                worker_starts=len(begun),
                interrupted=sorted(i for i in begun if not bits[i]),
                flags_sha256=sha256(bits).hexdigest(),
            )
        )
        before = bits
    if prior:
        require(
            before == plan[4::5], "resume flags differ from the last saved successes"
        )
    return prior


def audit(progress):
    record = inputs()
    info = record["identity"]["export"]
    count = info["declarations"]
    key = record["checkpoint_key"]
    plan = (WORK / "plan.bin").read_bytes()
    prior = plan[4::5]
    require(len(plan) == 5 * count and set(prior) <= {0, 1}, "invalid plan")
    order = sha256()
    for name, _ in struct.iter_unpack(">4sB", plan):
        order.update(name)
    require(order.hexdigest() == info["order_sha256"], "plan order")
    copies = [snapshot(p, key, count) for p in WORK.glob("checkpoint.[01].json")]
    if not copies and progress:
        print("Inputs and plan match. No durable checks yet.")
        return
    require(copies, "no saved progress")
    latest, flags = max(copies, key=lambda pair: pair[0]["generation"])
    for old in [prior] + [b for _, b in copies]:
        require(all(x <= y for x, y in zip(old, flags)), "progress decreased")
    delivery = read("delivery.json")
    require(
        delivery["key"] == key and delivery["bytes"] > info["bytes"],
        "delivery identity",
    )
    previous_runs = history(plan, key, delivery)
    print(
        "Durable checks",
        latest["checked"],
        "of",
        count,
        "including",
        latest["links_checked"],
        "links at",
        latest["time"],
        flush=True,
    )
    if progress:
        return
    verdict = read("accepted.json")
    require(
        verdict["identity"] == record["identity"]
        and verdict["manifest"] == record["manifest"],
        "verdict identity",
    )
    require(
        verdict["checker_exit"] == 0 and verdict["checkpoints"] == latest["generation"],
        "exit or generation",
    )
    require(
        verdict["previous"] == sum(prior)
        and verdict["checked_here"] + sum(prior) == count,
        "resume counts",
    )
    require(
        verdict["total_checked"] == latest["checked"] == count and all(flags),
        "missing checks",
    )
    require(
        verdict["delivered_bytes"] == delivery["bytes"]
        and verdict["delivered_sha256"] == delivery["sha256"],
        "delivery receipt",
    )
    require(
        datetime.fromisoformat(verdict["finished"])
        >= datetime.fromisoformat(verdict["started"]),
        "timestamps",
    )
    decimal = read("decimal.json")
    require(
        decimal["transport_sha256"] == info["sha256"]
        and decimal["decimal_sha256"] == delivery["sha256"]
        and decimal["bytes"] == delivery["bytes"]
        and decimal["converted"] > 0,
        "independent decimal reconstruction",
    )
    statement = read("statement.json")
    tests = read("statement-controls.json")
    require(
        tests["statement_sha256"] == STOCK_HASH
        and tests["binder_renaming_passed"]
        and tests["rejected"] == {"numerator": 1, "denominator": 1, "rounding": 1},
        "statement controls",
    )
    require(
        statement["transport_sha256"] == info["sha256"]
        and statement["statement_sha256"] == STOCK_HASH
        and statement["leanexport_sha256"] == record["manifest"]["leanexport_sha256"]
        and statement["theorem"] == ROOTS[-1]
        and statement["statement"] == STATEMENT
        and statement["matched_declarations"] == 3869,
        "stock statement comparison",
    )
    # Cross-check each scheduled declaration against the last invocation's worker trace.
    begun = Counter()
    seen = False
    for line in (WORK / "checker.log").open():
        if line.strip() == verdict["started"]:
            seen = True
            begun.clear()
        elif seen and line.startswith("begin "):
            _, worker, slot, ms = line.split()
            require(
                0 <= int(worker) < verdict["workers"] and int(ms) >= 0, "worker log"
            )
            begun[int(slot)] += 1
    require(
        seen and begun == Counter(i for i, b in enumerate(prior) if not b),
        "worker trace",
    )
    fresh, ids, links = inventory(PROOF)
    require(
        fresh == info and len(ids) == count and identity(fresh) == record["identity"],
        "fresh inventory",
    )
    require(
        sum(flags[i] for i in links)
        == len(set(links))
        == latest["links_checked"]
        == sum(PLANS.values()),
        "link coverage",
    )
    require(
        read("accepted.json") == verdict
        and source() == record["manifest"]["sources_sha256"],
        "changed during audit",
    )
    stats = {k: v for k, v in verdict.items() if k not in ("identity", "manifest")}
    record.update(
        replay=stats,
        interrupted_runs=previous_runs,
        independent_decimal=decimal,
        final_checkpoint=latest,
        worker_starts=sum(begun.values()),
        statement=statement,
        statement_controls=tests,
    )
    save(WORK / "audited.json", record)
    print(
        "ACCEPTED. The final declaration, full export, worker trace and receipt agree."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--progress", action="store_true", help="live inputs and checkpoint only"
    )
    audit(p.parse_args().progress)
