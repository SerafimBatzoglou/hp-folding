"""Bind a complete decimal proof to its closed initial segment, byte for byte."""

from hashlib import sha256
import json

from nanoda_export import MANIFEST, PROOF, WORK, digest, require, save, source, flush
from nanoda_prefix import DIR, HEAD, SIZE, HASH
from nanoda_run import inventory, now, stream

FULL_SIZE = 38_685_975_623
FULL_HASH = "fd0a33be08be03d9e3a6ca746f8c9e23957a9734d29fb432288f46717ed64f05"


def prepare():
    m = json.loads(MANIFEST.read_text())
    require(
        m["sources_sha256"] == source() and digest(PROOF) == m["compressed_sha256"],
        "proof inputs",
    )
    info, _, _ = inventory(PROOF)
    require(
        all(info[k] == m[k] for k in ("bytes", "sha256", "compressed_sha256")),
        "proof inventory",
    )
    save(WORK / "inventory.json", info)
    DIR.mkdir(exist_ok=True)
    compare = HEAD.exists()
    part = HEAD.with_suffix(".partial")
    h = sha256()
    initial = sha256()
    n = 0
    with stream(PROOF, decimal=True) as f, (
        HEAD.open("rb") if compare else part.open("wb")
    ) as prefix:
        for b in iter(lambda: f.read(1 << 20), b""):
            if n < SIZE:
                p = b[: SIZE - n]
                if compare:
                    require(prefix.read(len(p)) == p, "different initial bytes")
                else:
                    require(prefix.write(p) == len(p), "short prefix write")
                initial.update(p)
            h.update(b)
            n += len(b)
            if n % (1 << 30) == 0:
                print(now(), n, flush=True)
        if compare:
            require(not prefix.read(1), "extra prefix bytes")
        else:
            flush(prefix)
    require(
        n == FULL_SIZE and h.hexdigest() == FULL_HASH and initial.hexdigest() == HASH,
        "decimal identities",
    )
    if not compare:
        part.replace(HEAD)
    require(
        digest(HEAD) == HASH and digest(PROOF) == m["compressed_sha256"], "file changed"
    )
    result = dict(
        bytes=n,
        sha256=h.hexdigest(),
        prefix_sha256=initial.hexdigest(),
        prefix_bytes=SIZE,
        transport_sha256=m["sha256"],
    )
    save(WORK / "stream.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    prepare()
