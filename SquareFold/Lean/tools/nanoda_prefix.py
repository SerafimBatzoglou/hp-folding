"""Run the original Nanoda checker on a closed initial segment of the decimal stream."""

import json
import resource
import sys
from nanoda_export import WORK, MANIFEST, require, save, source
from nanoda_run import AX, inventory, replay

DIR = WORK / "prefix"
HEAD = DIR / "head.ndjson"
SIZE = 3_816_374_213
COUNT = 69_928
HASH = "6de29ac2a4b47728b6662263b3cd03beaaced02925aded09f37d81d6b47285b6"


def prefix(workers):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    receipt = DIR / "accepted.json"
    require(not receipt.exists(), "prefix already checked")
    m = json.loads(MANIFEST.read_text())
    require(m["sources_sha256"] == source(), "proof sources")
    info, ids, links = inventory(HEAD, production=False)
    require(info["sha256"] == HASH and info["bytes"] == SIZE, "prefix bytes")
    require(
        info["axioms"] == AX and len(ids) == COUNT and not links, "prefix inventory"
    )
    save(DIR / "inventory.json", info)
    v = replay(HEAD, DIR, info, ids, links, workers)
    require(
        m["sources_sha256"] == source() and v["delivered_sha256"] == HASH,
        "changed inputs",
    )
    save(receipt, v)
    print("Prefix checked", v["total_checked"], "of", COUNT)


if __name__ == "__main__":
    import fcntl

    with (DIR / "run.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        prefix(int(sys.argv[1]))
