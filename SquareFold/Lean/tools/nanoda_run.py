"""Crash-resumable, full-declaration Nanoda replay. See ../NANODA.md."""

import argparse
from collections import Counter
from contextlib import contextmanager
import ctypes
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import resource
import selectors
import struct
import subprocess as sp
import sys
import time
import zlib
from hashlib import sha256

from nanoda_export import (
    WORK,
    PROOF,
    MANIFEST,
    ROOTS,
    digest,
    flush,
    lock,
    require,
    save,
    source,
)

TOOL = Path(__file__).resolve()
BIN = WORK / "nanoda-check"
CFG = TOOL.with_name("nanoda.json")
REV = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"
AX = ["Classical.choice", "Quot.sound", "propext"]
QUOT = {"Quot": "type", "Quot.mk": "ctor", "Quot.ind": "ind", "Quot.lift": "lift"}
TAGS = tuple(
    b'{"' + k + b'":'
    for k in [b"def", b"thm", b"opaque", b"inductive", b"quot", b"axiom"]
)
PLANS = {
    "Batch24W18": 3938,
    "Batch26W19": 1341,
    "Batch27W20": 7947,
    "Batch28W21": 14253,
    "Batch28W21B": 16188,
    "Batch28W21C": 16418,
}
LINK = re.compile(r"SquareFold\.Circle\.Orbit\.(Batch\w+)\.link(\d+)")
FINAL = [
    "SquareFold.Circle.Short.through60",
    "SquareFold.Circle.Orbit.Batch28W21.covered",
]
FINAL += [
    "SquareFold.Circle.Orbit.Batch" + name
    for name in (
        "27W20.total227",
        "28W21.total296",
        "28W21B.total323",
        "28W21C.total250",
    )
]
STATEMENT = "SquareFold.Public.Theorem"
RESTORE = WORK / "restore"


@contextmanager
def stream(path, decimal=False):
    """Plain stock exports for the controls. Decompress production data without a second disk copy."""
    if path.suffix != ".zst":
        with path.open("rb") as f:
            yield f
        return
    with sp.Popen(["zstd", "-qdc", path], stdout=sp.PIPE) as z:
        try:
            if decimal:
                with sp.Popen([RESTORE], stdin=z.stdout, stdout=sp.PIPE) as conv:
                    z.stdout.close()
                    try:
                        yield conv.stdout
                        require(conv.wait() == 0, "invalid natural literal encoding")
                    finally:
                        if conv.poll() is None:
                            conv.kill()
            else:
                yield z.stdout
            require(z.wait() == 0, "zstd stream error")
        finally:
            if z.poll() is None:
                z.kill()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def hash_obj(obj):
    return sha256(
        json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def inventory(path, production=True):
    """Separate check of declaration order, inputs and required statement names."""
    names, ids, claimed = [""], [], set()
    count, roots, axioms, quot, types = Counter(), {}, [], {}, {}
    plans = {k: set() for k in PLANS}
    links = []
    heads = {}
    h = sha256()
    size = 0
    with stream(path) as f:
        line = f.readline()
        h.update(line)
        size += len(line)
        meta = json.loads(line)["meta"]
        require(meta["lean"]["version"] == "4.36.0", "unexpected Lean")
        require(
            meta["lean"]["githash"] == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
            "Lean revision",
        )
        for line in f:
            h.update(line)
            size += len(line)
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                item = row.get("str", row.get("num"))
                prefix = item["pre"]
                require(
                    row["in"] == len(names) and 0 <= prefix < len(names), "name order"
                )
                name = ((names[prefix] + ".") if prefix else "") + str(
                    item.get("str", item.get("i"))
                )
                if name == STATEMENT:
                    heads[b'{"const":{"name":' + str(len(names)).encode() + b","] = name
                names.append(name)
            elif line.startswith(TAGS):
                ((kind, entry),) = json.loads(line).items()
                count[kind] += 1
                entries = (
                    entry["types"] + entry["ctors"] + entry["recs"]
                    if kind == "inductive"
                    else [entry]
                )
                for d in entries:
                    idx = d["name"]
                    require(
                        0 < idx < len(names) and idx not in claimed,
                        "duplicate or missing declaration",
                    )
                    claimed.add(idx)
                    name = names[idx]
                    if kind == "def":
                        require(d["safety"] == "safe", name)
                    if kind in ("inductive", "axiom", "opaque"):
                        require(d["isUnsafe"] is False, name)
                    if kind == "axiom":
                        axioms.append(name)
                    if kind == "quot":
                        quot[name] = d["kind"]
                    if kind == "thm" and name in ROOTS + FINAL:
                        require(name not in roots, "duplicate root")
                        roots[name] = dict(
                            slot=len(ids), type=d["type"], proof=d["value"]
                        )
                    if kind == "thm" and (m := LINK.fullmatch(name)) and m[1] in plans:
                        plans[m[1]].add(int(m[2]))
                        links.append(len(ids))
                    ids.append(idx)
            elif line.startswith(b'{"const":{"name":'):
                for prefix, name in heads.items():
                    if line.startswith(prefix):
                        types[json.loads(line)["ie"]] = name
    if production:
        require(quot == QUOT and count["quot"] == 4, "quotient primitives")
        require(sorted(axioms) == AX, ("unexpected axioms", axioms))
        require(
            set(roots) == set(ROOTS + FINAL),
            ("missing theorem", (set(ROOTS + FINAL) - set(roots))),
        )
        require(types[roots[ROOTS[-1]]["type"]] == STATEMENT, "main statement")
        require(roots[ROOTS[-1]]["slot"] == len(ids) - 1, "last root")
        for name, n in PLANS.items():
            require(
                plans[name] == set(range(n)), ("missing links", name, len(plans[name]))
            )
        require(len(links) == sum(PLANS.values()), "link count")
    info = dict(
        metadata=meta,
        bytes=size,
        compressed_sha256=digest(path),
        sha256=h.hexdigest(),
        declarations=len(ids),
        roots=roots,
        axioms=sorted(axioms),
        kinds=dict(count),
        links=len(links),
        tables={k: len(v) for k, v in plans.items()},
        order_sha256=sha256(b"".join(struct.pack(">I", i) for i in ids)).hexdigest(),
    )
    return info, ids, links


def identity(info):
    conf = json.loads(CFG.read_text())
    require(
        conf
        == dict(
            use_stdin=True,
            pp_to_stdout=True,
            print_success_message=True,
            permitted_axioms=AX,
            unpermitted_axiom_hard_error=True,
            num_threads=1,
            nat_extension=True,
            string_extension=True,
        ),
        "configuration",
    )
    return dict(
        export=info,
        config_sha256=digest(CFG),
        nanoda_rev=REV,
        binary_sha256=digest(BIN),
        driver_sha256=digest(TOOL.with_name("nanoda_check.rs")),
        supervisor_sha256=digest(TOOL),
        helper_sha256=digest(TOOL.with_name("nanoda_export.py")),
        restore_sha256=digest(RESTORE),
    )


class Progress:
    """Two alternating, checksummed copies. One flag per successful check_declar call."""

    def __init__(self, directory, info, links):
        self.directory = directory
        self.key = hash_obj(identity(info))
        self.links = links
        self.generation = 0
        self.done = bytearray(info["declarations"])
        self.count = self.base = 0
        self.last = time.monotonic()
        files = [directory / f"checkpoint.{i}.json" for i in range(2)]
        for path in files:
            if not path.exists():
                continue
            obj = json.loads(path.read_text())
            checksum = obj.pop("checksum")
            require(hash_obj(obj) == checksum, f"damaged checkpoint {path}")
            require(
                obj["key"] == self.key,
                "proof or checker changed, refusing to reuse work",
            )
            bits = zlib.decompress(bytes.fromhex(obj["flags"]))
            require(
                len(bits) == len(self.done)
                and set(bits) <= {0, 1}
                and sum(bits) == obj["checked"],
                "invalid checkpoint bits",
            )
            if obj["generation"] > self.generation:
                self.generation = obj["generation"]
                self.done[:] = bits
                self.base = self.count = obj["checked"]

    def record(self, i):
        require(
            0 <= i < len(self.done) and not self.done[i],
            "unexpected or repeated success",
        )
        self.done[i] = 1
        self.count += 1
        if self.count - self.base >= 4096 or time.monotonic() - self.last >= 30:
            self.commit()

    def commit(self):
        if self.base == self.count:
            return
        self.generation += 1
        data = dict(
            key=self.key,
            generation=self.generation,
            checked=self.count,
            total=len(self.done),
            links_checked=sum(self.done[i] for i in self.links),
            time=now(),
            flags=zlib.compress(self.done, 1).hex(),
        )
        data["checksum"] = hash_obj(data)
        save(self.directory / f"checkpoint.{self.generation % 2}.json", data)
        self.base, self.last = self.count, time.monotonic()
        print(
            now(),
            "checkpoint",
            self.generation,
            self.count,
            "/",
            len(self.done),
            "links",
            data["links_checked"],
            flush=True,
        )


def footprint(pid):
    """macOS rusage_info_v0. Resident bytes alone miss compressed memory."""
    info = (ctypes.c_uint64 * 12)()  # 16-byte UUID followed by ten 64-bit fields
    lib = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
    if lib.proc_pid_rusage(pid, 0, ctypes.byref(info)) != 0:
        raise OSError(ctypes.get_errno(), "cannot read checker footprint")
    return info[9]  # ri_phys_footprint


def guard(child, budget):
    if child.poll() is not None:
        return
    try:
        size = footprint(child.pid)
    except OSError:
        if child.poll() is not None:
            return
        raise
    require(size <= budget, f"checker footprint {size} bytes exceeds {budget} bytes")


def responses(stream, progress, child):
    """Flush successes on the timer even when all workers have long checks."""
    buf = b""
    limit = int(os.environ.get("SQUARE_NANODA_LIMIT_GIB", "27"))
    require(16 <= limit <= 36, "invalid footprint limit")
    next_check = 0
    with selectors.DefaultSelector() as selector:
        selector.register(stream, selectors.EVENT_READ)
        while True:
            if sys.platform == "darwin" and time.monotonic() >= next_check:
                guard(child, limit << 30)
                next_check = time.monotonic() + 2
            if time.monotonic() - progress.last >= 30:
                progress.commit()
            if not selector.select(timeout=1):
                continue
            data = os.read(stream.fileno(), 65536)
            if not data:
                require(not buf, "truncated response")
                return
            *lines, buf = (buf + data).split(b"\n")
            yield from lines


def replay(path, work, info, ids, links, workers):
    progress = Progress(work, info, links)
    total = len(ids)
    before = progress.count
    require(total > 0 and total == len(progress.done), "invalid export size")
    print(now(), "resuming from", before, "of", total, flush=True)
    plan = work / "plan.bin"
    with plan.open("wb") as f:
        for i, flag in zip(ids, progress.done):
            f.write(struct.pack(">IB", i, flag))
    start = now()
    h = sha256()
    with (work / "checker.log").open("ab") as log:
        log.write((start + "\n").encode())
        log.flush()
        with sp.Popen(
            [BIN, CFG, plan, str(workers)], stdin=sp.PIPE, stdout=sp.PIPE, stderr=log
        ) as p:
            try:
                delivered = 0
                limit = int(os.environ.get("SQUARE_NANODA_LIMIT_GIB", "27"))
                require(16 <= limit <= 36, "invalid footprint limit")
                require(digest(path) == info["compressed_sha256"], "changed export")
                with stream(path, decimal=True) as f, p.stdin:
                    for b in iter(lambda: f.read(1 << 20), b""):
                        require(p.stdin.write(b) == len(b), "short delivery")
                        h.update(b)
                        delivered += len(b)
                        if delivered % (64 << 20) == 0 and sys.platform == "darwin":
                            guard(p, limit << 30)
                        if delivered % (1 << 30) == 0:
                            print(now(), "delivered", delivered, flush=True)
                # Bind all restarts to the exact same restored decimal NDJSON stream.
                receipt = dict(key=progress.key, sha256=h.hexdigest(), bytes=delivered)
                delivery = work / "delivery.json"
                if delivery.exists() or before:
                    require(
                        json.loads(delivery.read_text()) == receipt,
                        "delivery changed on restart",
                    )
                else:
                    save(delivery, receipt)
                require(
                    digest(path) == info["compressed_sha256"],
                    "proof changed during delivery",
                )
                expected = total - before
                replies = responses(p.stdout, progress, p)
                require(
                    next(replies, None) == f"ready {total} {expected}".encode(),
                    "Nanoda parse or schedule failure, see checker.log",
                )
                print(
                    now(),
                    "Nanoda checking",
                    expected,
                    "declarations with",
                    workers,
                    "workers",
                    flush=True,
                )
                for line in replies:
                    if line == f"complete {expected}".encode():
                        break
                    require(re.fullmatch(rb"ok [0-9]+", line), "unknown response")
                    progress.record(int(line[3:]))
                else:
                    raise RuntimeError(
                        "Nanoda stopped before completion, see checker.log"
                    )
                require(
                    next(replies, None) is None and p.wait() == 0,
                    "checker did not exit cleanly",
                )
            except BaseException:
                if p.poll() is None:
                    p.kill()
                raise
            finally:
                progress.commit()
    require(progress.count == total and all(progress.done), "incomplete coverage")
    require(progress.key == hash_obj(identity(info)), "checker changed during run")
    require(digest(path) == info["compressed_sha256"], "proof changed during run")
    return dict(
        identity=identity(info),
        workers=workers,
        started=start,
        finished=now(),
        previous=before,
        checked_here=total - before,
        total_checked=progress.count,
        checkpoints=progress.generation,
        checker_exit=p.returncode,
        delivered_bytes=delivered,
        delivered_sha256=h.hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 9), default=2)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with lock():
        manifest = json.loads(MANIFEST.read_text())
        require(
            source() == manifest["sources_sha256"]
            and manifest["exporter_exit"] == manifest["zstd_exit"] == 0,
            "sources",
        )
        print(now(), "auditing export", flush=True)
        info, ids, links = inventory(PROOF)
        require(
            all(
                manifest[k] == info[k] for k in ["bytes", "sha256", "compressed_sha256"]
            ),
            "proof identity",
        )
        save(WORK / "inventory.json", info)
        verdict = replay(PROOF, WORK, info, ids, links, args.workers)
        require(source() == manifest["sources_sha256"], "sources changed during check")
        verdict["manifest"] = manifest
        save(WORK / "accepted.json", verdict)
        print("ACCEPTED", json.dumps(verdict, sort_keys=True))


if __name__ == "__main__":
    main()
