"""Audit HP3D's saved Nanoda work. Only the default mode accepts a final result."""
import argparse
from datetime import datetime
import json
import struct
import zlib
from hashlib import sha256

from nanoda_export import LEAN, MANIFEST, PROOF, WORK, ROOTS, require, source
from nanoda_run import AX, hash_obj, identity, inventory

COUNT = 555567
LINKS = 113974
PROOF_HASH = "502cb7c2d4aa27edde4ee72367240e98c1821323fe0829d3898a76b6a2436682"
SOURCE = "d47acfb64cc607affcbbf115931df91a25959d4c"


def read(path):
    return json.loads(path.read_text())


def snapshot(path, key):
    data = read(path)
    require(data.pop("checksum") == hash_obj(data), "invalid checkpoint checksum")
    require(data["key"] == key and data["total"] == COUNT, "wrong checkpoint identity")
    require(path.name == f"checkpoint.{data['generation'] % 2}.json", "checkpoint parity")
    flags = zlib.decompress(bytes.fromhex(data.pop("flags")))
    require(len(flags) == COUNT and set(flags) <= {0, 1}, "invalid bitmap")
    require(sum(flags) == data["checked"] and 0 <= data["links_checked"] <= LINKS,
            "invalid checkpoint count")
    return data, flags


def check_verdict(v, record, latest, previous):
    require(v["identity"] == record["identity"] and v["manifest"] == record["manifest"],
            "verdict identity mismatch")
    require(v["delivered_sha256"] == PROOF_HASH, "input stream mismatch")
    require(v["checker_exit"] == 0, "unsuccessful exit")
    require(v["previous"] == previous and v["checked_here"] == COUNT-previous and
            v["total_checked"] == latest["checked"] == COUNT, "missing declarations")
    require(v["checkpoints"] == latest["generation"] and latest["links_checked"] == LINKS,
            "incomplete final checkpoint")
    require(datetime.fromisoformat(v["finished"]) >= datetime.fromisoformat(v["started"]),
            "invalid times")


def audit(progress=False):
    record = read(LEAN / "NANODA_INPUT.json")
    manifest = read(MANIFEST)
    info = read(WORK / "inventory.json")
    ident = identity(info)
    key = hash_obj(ident)
    require(record == dict(manifest=manifest, identity=ident, checkpoint_key=key),
            "published inputs differ from local inputs")
    require(manifest["source_commit"] == SOURCE and manifest["sources_sha256"] == source()
            and manifest["exporter_exit"] == 0 and manifest["roots"] == ROOTS, "Lean sources")
    require(manifest["sha256"] == info["sha256"] == PROOF_HASH and
            manifest["bytes"] == info["bytes"] == PROOF.stat().st_size, "export identity")
    require(info["declarations"] == COUNT and info["strip_links"] == LINKS and
            info["axioms"] == AX and set(info["roots"]) == set(ROOTS), "unexpected scope")
    controls = read(LEAN / "NANODA_CONTROLS.json")
    require(controls == read(WORK / "controls.json") and
            controls["driver_sha256"] == ident["binary_sha256"], "wrong controls")

    plan = (WORK / "plan.bin").read_bytes()
    require(len(plan) == 5*COUNT and set(plan[4::5]) <= {0, 1}, "invalid plan")
    order = sha256()
    for name, _ in struct.iter_unpack(">4sB", plan):
        order.update(name)
    require(order.hexdigest() == info["order_sha256"], "wrong plan order")
    copies = [snapshot(p, key) for p in WORK.glob("checkpoint.[01].json")]
    require(copies, "no durable checkpoint yet")
    latest, flags = max(copies, key=lambda pair: pair[0]["generation"])
    prior = plan[4::5]
    for previous in [prior] + [bits for _, bits in copies]:
        require(all(x <= y for x, y in zip(previous, flags)), "progress went backwards")
    recovery = (44315, 44320, 54010, 54020, 54028, 54031, 54043, 54082, 54088,
                54113, 54129, 54157)
    require(all(flags[i] for i in recovery), "recovery checks missing")
    print("Durable checks", latest["checked"], "of", COUNT, "links", latest["links_checked"],
          "of", LINKS, "generation", latest["generation"], latest["time"])
    if progress:
        print("Progress only. No acceptance verdict requested.")
        return

    # Re-inventory the complete file and count set bits on the actual strip positions.
    v = read(WORK / "accepted.json")
    check_verdict(v, record, latest, sum(prior))
    fresh, ids, links = inventory(PROOF)
    require(fresh == info and len(ids) == COUNT and all(flags), "full inventory mismatch")
    require(sum(flags[i] for i in links) == len(set(links)) == LINKS, "strip coverage")
    require(v == read(WORK / "accepted.json") and identity(fresh) == ident,
            "receipt or checker changed during audit")
    print("ACCEPTED. All four roots, the full export and the saved receipt agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--progress", action="store_true",
                        help="only check the live plan, identity and checkpoint bits")
    audit(parser.parse_args().progress)
