"""Rebuild the entire decimal input digest with Python integers, without the C codec."""

from hashlib import sha256
import json
import sys

from nanoda_export import WORK, PROOF, MANIFEST, digest, require, save
from nanoda_run import stream, now


def audit():
    # Apply only to our own already inventoried input. The largest table
    # integers have more decimal digits than Python's normal conversion limit.
    sys.set_int_max_str_digits(2_000_000)
    manifest = json.loads(MANIFEST.read_text())
    reference = WORK / "delivery.json"
    if not reference.exists():
        reference = WORK / "stream.json"
    delivery = json.loads(reference.read_text())
    require(digest(PROOF) == manifest["compressed_sha256"], "archive")
    stored = sha256()
    sent = sha256()
    count = total = largest = 0
    with stream(PROOF) as lines:
        for line in lines:
            stored.update(line)
            if line.startswith(b'{"ie":') and b',"natVal":"0x' in line[:60]:
                row = json.loads(line)
                n = int(row["natVal"], 16)
                require(
                    n.bit_length() > 512 and row["natVal"] == hex(n),
                    "noncanonical natural",
                )
                prefix = b'{"ie":' + str(row["ie"]).encode() + b',"natVal":"'
                require(
                    line == prefix + hex(n).encode() + b'"}\n',
                    "unexpected literal record",
                )
                decimal = str(n).encode()
                line = prefix + decimal + b'"}\n'
                count += 1
                largest = max(largest, len(decimal))
                if count % 10000 == 0:
                    print(
                        now(),
                        "converted",
                        count,
                        "naturals",
                        total,
                        "bytes",
                        flush=True,
                    )
            sent.update(line)
            total += len(line)
    require(stored.hexdigest() == manifest["sha256"], "transport")
    require(
        total == delivery["bytes"] and sent.hexdigest() == delivery["sha256"],
        "decimal input",
    )
    result = dict(
        transport_sha256=stored.hexdigest(),
        decimal_sha256=sent.hexdigest(),
        bytes=total,
        converted=count,
        largest_digits=largest,
        python=sys.version.split()[0],
    )
    save(WORK / "decimal.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    audit()
