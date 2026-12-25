"""Recount a published HP3D checkpoint directly from the full Nanoda export.

Reading the published milestone needs only Python, the two JSON records and
the export. The optional --publish action runs the local audit as well.
Use --receipt to compare a completed run's receipt with the published files.
This tool never issues an acceptance receipt or checks a proof term itself.
"""
import argparse
from collections import Counter
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import zlib

LEAN = Path(__file__).resolve().parents[1]
WORK = LEAN.parent / ".scratch" / "nanoda"
PROOF = WORK / "hp3d.ndjson"
PROGRESS = LEAN / "NANODA_PROGRESS.json"
SOURCE = "d47acfb64cc607affcbbf115931df91a25959d4c"
EXPORT = "502cb7c2d4aa27edde4ee72367240e98c1821323fe0829d3898a76b6a2436682"
FAMILIES = {"Burst.Witness": 1082, "Flex.W7": 637, "Flex.W19": 1107,
            "Flex.W6": 8496, "Flex.W5": 10890, "Flex.W2": 15335,
            "Flex.W20": 15907, "Flex.W1": 60520}
ROOTS = {"HP3D.three_quarters" + suffix
         for suffix in ("", "_against_all", "_machine", "_optimum")}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def checksum(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def positions(path, record):
    """Look up every expected theorem by name, independently of the supervisor."""
    meta = record["identity"]["export"]
    manifest = record["manifest"]
    check(manifest["source_commit"] == SOURCE and manifest["exporter_exit"] == 0, "source")
    check(set(manifest["roots"]) == set(meta["roots"]) == ROOTS, "public roots")
    check(manifest["bytes"] == meta["bytes"] == path.stat().st_size, "export size")
    expected = {f"HP3D.Profile.Runs.Strip.Detour.Library.{family}.link{n}": family
                for family, size in FAMILIES.items() for n in range(1, size + 1)}
    names, roots, slots, axioms = [""], {}, {}, []
    proof_hash, order_hash, link_hash = sha256(), sha256(), sha256()
    prefixes = (b'{"in":', b'{"axiom":', b'{"def":', b'{"inductive":',
                b'{"opaque":', b'{"quot":', b'{"thm":')
    count = 0
    with path.open("rb") as stream:
        for line in stream:
            proof_hash.update(line)
            if not line.startswith(prefixes):
                continue
            row = json.loads(line)
            if "in" in row:
                check(row["in"] == len(names), "name order")
                part = row["str"] if "str" in row else row["num"]
                parent = names[part["pre"]]
                component = part["str"] if "str" in part else str(part["i"])
                names.append(parent + "." + component if parent else component)
                continue
            (kind, entry), = row.items()
            items = [entry]
            if kind == "inductive":
                items = entry["types"] + entry["ctors"] + entry["recs"]
            for decl in items:
                idx = decl["name"]
                name = names[idx]
                order_hash.update(idx.to_bytes(4, "big"))
                if kind == "axiom":
                    axioms.append(name)
                if name in ROOTS:
                    check(kind == "thm" and name not in roots, "root declaration")
                    check(meta["roots"][name] == {"type": decl["type"], "proof": decl["value"]},
                          "root expression references")
                    roots[name] = count
                if name in expected:
                    check(kind == "thm", "link is not a theorem")
                    slots[count] = expected.pop(name)
                    link_hash.update(count.to_bytes(4, "big"))
                count += 1
    check(proof_hash.hexdigest() == EXPORT == manifest["sha256"] == meta["sha256"], "proof hash")
    check(order_hash.hexdigest() == meta["order_sha256"], "declaration order")
    check(sorted(axioms) == meta["axioms"] == ["Classical.choice", "Quot.sound", "propext"],
          "axiom inventory")
    check(count == meta["declarations"] == 555567 and set(roots) == ROOTS, "declaration inventory")
    check(not expected and len(slots) == meta["strip_links"] == 113974, "missing link")
    return slots, roots, link_hash.hexdigest()


def recount(cp, key, slots, roots):
    payload = {k: v for k, v in cp.items() if k != "checksum"}
    check(cp["checksum"] == checksum(payload) and cp["key"] == key, "checkpoint identity")
    bits = zlib.decompress(bytes.fromhex(cp["flags"]))
    check(len(bits) == cp["total"] == 555567 and set(bits) <= {0, 1}, "invalid bitmap")
    check(sum(bits) == cp["checked"], "declaration count")
    counts = Counter(family for i, family in slots.items() if bits[i])
    check(sum(counts.values()) == cp["links_checked"], "link count")
    return bits, {f: counts[f] for f in FAMILIES}, sorted(n for n, i in roots.items() if bits[i])


def compare_receipt(receipt, record, cp, bits, families, checked_roots):
    """Cross-check an existing receipt without needing the original executable."""
    ident = record["identity"]
    check(receipt["identity"] == ident and receipt["manifest"] == record["manifest"],
          "receipt inputs")
    check(receipt["delivered_sha256"] == EXPORT, "delivered bytes")
    check(receipt["checker_exit"] == 0, "checker exit")
    check(ident["nanoda_rev"] == "7aa17cf6d5aca6a298db935f5a317076db2d1e25", "Nanoda revision")
    for label, file in [("driver", "nanoda_check.rs"), ("supervisor", "nanoda_run.py"),
                        ("helper", "nanoda_export.py"), ("config", "nanoda.json")]:
        check(sha256((LEAN / "tools" / file).read_bytes()).hexdigest() == ident[label + "_sha256"],
              "file mismatch " + file)
    controls = json.loads((LEAN / "NANODA_CONTROLS.json").read_text())
    check(controls["driver_sha256"] == ident["binary_sha256"], "controls binary")
    check(receipt["checkpoints"] == cp["generation"], "final generation")
    check(0 <= receipt["previous"] <= 555567 and
          receipt["previous"] + receipt["checked_here"] == receipt["total_checked"] ==
          cp["checked"] == len(bits) == 555567 and all(bits), "incomplete receipt")
    check(families == FAMILIES and cp["links_checked"] == 113974, "incomplete families")
    check(checked_roots == sorted(ROOTS), "incomplete roots")
    end = datetime.fromisoformat(receipt["finished"])
    check(end >= datetime.fromisoformat(receipt["started"]) and
          end >= datetime.fromisoformat(cp["time"]), "receipt time")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, default=PROOF)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--publish", action="store_true", help="refresh the local milestone JSON")
    mode.add_argument("--receipt", type=Path, help="require a matching full acceptance receipt")
    args = parser.parse_args()
    record = json.loads((LEAN / "NANODA_INPUT.json").read_text())
    key = checksum(record["identity"])
    check(key == record["checkpoint_key"], "input identity")
    slots, roots, slot_hash = positions(args.export, record)
    saved = json.loads(PROGRESS.read_text())
    check(saved["proof_sha256"] == EXPORT and saved["strip_slot_order_sha256"] == slot_hash,
          "milestone inputs")
    check(saved["verdict"] == "progress only", "incorrect record type")
    cp = saved["checkpoint"]
    bits, families, checked_roots = recount(cp, key, slots, roots)
    if "families" in saved:
        check(families == saved["families"] and checked_roots == saved["checked_roots"],
              "milestone breakdown")
    if args.publish:
        from nanoda_audit import audit
        from nanoda_export import save
        check(args.export.resolve() == PROOF.resolve(), "publish only from the local replay")
        audit(progress=True)
        live = max((json.loads(p.read_text()) for p in WORK.glob("checkpoint.[01].json")),
                   key=lambda x: x["generation"])
        new, families, checked_roots = recount(live, key, slots, roots)
        check(live["generation"] >= cp["generation"] and all(a <= b for a, b in zip(bits, new)),
              "loss of prior work")
        cp = live
        saved.update(checkpoint=cp, families=families, checked_roots=checked_roots)
        save(PROGRESS, saved)
    print(cp["time"], "generation", cp["generation"], "declarations", cp["checked"],
          "strip links", cp["links_checked"])
    for name, size in FAMILIES.items():
        print(name, families[name], "/", size)
    print("Public roots with saved checks", checked_roots)
    if args.receipt:
        compare_receipt(json.loads(args.receipt.read_text()), record, cp, bits, families,
                        checked_roots)
        print("Full receipt matches the published files and export.")
    else:
        print("Progress only. No acceptance verdict.")


if __name__ == "__main__":
    main()
