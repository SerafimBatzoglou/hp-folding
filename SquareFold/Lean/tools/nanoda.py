"""Start the square HP Nanoda replay in a separate session, or report local state."""

import argparse
import json
import os
import subprocess as sp
import sys
import time

from nanoda_export import MANIFEST, PROOF, WORK, digest, lock, require, save
from nanoda_run import BIN, TOOL, hash_obj, now


def status():
    try:
        with lock():
            print("No active export or replay.")
    except BlockingIOError:
        print("Export or replay lock held.")
    for name in ("started.json", "inventory.json", "accepted.json"):
        path = WORK / name
        if path.exists():
            data = json.loads(path.read_text())
            print(
                name,
                {
                    k: data[k]
                    for k in (
                        "pid",
                        "started",
                        "declarations",
                        "links",
                        "finished",
                        "total_checked",
                        "checker_exit",
                    )
                    if k in data
                },
            )
    records = []
    for file in WORK.glob("checkpoint.[01].json"):
        obj = json.loads(file.read_text())
        require(obj.pop("checksum") == hash_obj(obj), "checkpoint digest mismatch")
        del obj["flags"]
        records.append(obj)
    if records:
        print("Latest saved progress", max(records, key=lambda r: r["generation"]))
    print("Log", WORK / "run.log")


def start(workers):
    # Release the preliminary lock before the child takes its own exclusive lock.
    with lock():
        require(PROOF.is_file() and MANIFEST.is_file(), "export not finished")
        require(not (WORK / "accepted.json").exists(), "a final receipt already exists")
        controls = json.loads((WORK / "controls.json").read_text())
        require(digest(BIN) == controls["driver_sha256"], "rerun nanoda_test.py")
    with (WORK / "run.log").open("ab") as log:
        p = sp.Popen(
            [sys.executable, "-B", "-u", TOOL, "--workers", str(workers)],
            cwd=TOOL.parents[1],
            env=dict(os.environ, TMPDIR=str(WORK)),
            stdin=sp.DEVNULL,
            stdout=log,
            stderr=sp.STDOUT,
            start_new_session=True,
        )
    time.sleep(1)
    require(p.poll() is None, "startup failed, see run.log")
    save(WORK / "started.json", dict(pid=p.pid, workers=workers, started=now()))
    status()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["start", "status"])
    parser.add_argument("--workers", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    if args.command == "start":
        start(args.workers)
    else:
        status()
