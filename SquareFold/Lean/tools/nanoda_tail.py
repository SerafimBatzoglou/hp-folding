"""Check the complement of a fully verified initial segment, in the full parsed environment."""

from hashlib import sha256
import json
from pathlib import Path
import re
import resource
import struct
import subprocess as sp
import sys

from nanoda_export import WORK, PROOF, MANIFEST, require, save, digest, source, lock
from nanoda_prefix import DIR, HEAD, SIZE, COUNT, HASH
from nanoda_run import (
    AX,
    BIN,
    CFG,
    Progress,
    guard,
    inventory,
    identity,
    now,
    responses,
    stream,
)
from nanoda_stream import FULL_SIZE, FULL_HASH

TAIL = WORK / "tail"
TOOL = Path(__file__).resolve()


def read(path):
    return json.loads(path.read_text())


def split_inputs(info, ids, links):
    manifest = read(MANIFEST)
    require(source() == manifest["sources_sha256"], "source identity")
    require(
        read(WORK / "stream.json")
        == dict(
            bytes=FULL_SIZE,
            sha256=FULL_HASH,
            prefix_sha256=HASH,
            prefix_bytes=SIZE,
            transport_sha256=info["sha256"],
        ),
        "stream binding",
    )
    require(
        info == read(WORK / "inventory.json")
        and all(
            manifest[k] == info[k] for k in ("bytes", "sha256", "compressed_sha256")
        ),
        "full inventory",
    )
    require(all(i >= COUNT for i in links), "unexpected link in prefix")
    small, head_ids, head_links = inventory(HEAD, production=False)
    require(
        small["sha256"] == HASH and small["bytes"] == SIZE and small["axioms"] == AX,
        "prefix inventory",
    )
    require(head_ids == ids[:COUNT] and not head_links, "prefix declaration order")
    first = read(DIR / "accepted.json")
    require(
        first["identity"] == identity(small) and first["checker_exit"] == 0,
        "prefix checker",
    )
    require(
        first["delivered_sha256"] == HASH and first["delivered_bytes"] == SIZE,
        "prefix delivery",
    )
    require(
        first["total_checked"] == COUNT == first["checked_here"] + first["previous"],
        "prefix count",
    )
    verified = Progress(DIR, small, head_links)
    require(
        verified.count == COUNT
        and all(verified.done)
        and verified.generation == first["checkpoints"],
        "missing prefix checks",
    )
    # The second bitmap remains zero for all prefix slots, including after a restart.
    staged = dict(
        info,
        split_at=COUNT,
        prefix_key=verified.key,
        tail_controller=digest(TOOL),
        prefix_controller=digest(TOOL.with_name("nanoda_prefix.py")),
        stream_controller=digest(TOOL.with_name("nanoda_stream.py")),
    )
    return verified, staged


def deliver(
    p, proof=PROOF, head=HEAD, size=SIZE, full_size=FULL_SIZE, full_hash=FULL_HASH
):
    h = sha256()
    total = matched = 0
    with stream(proof, decimal=True) as f, head.open("rb") as prefix, p.stdin:
        for block in iter(lambda: f.read(1 << 20), b""):
            if matched < size:
                initial = block[: size - matched]
                require(
                    initial == prefix.read(len(initial)),
                    "prefix bytes differ from delivery",
                )
                matched += len(initial)
            require(p.stdin.write(block) == len(block), "short write")
            h.update(block)
            total += len(block)
            if total % (64 << 20) == 0 and sys.platform == "darwin":
                guard(p, 27 << 30)
            if total % (1 << 30) == 0:
                print(now(), "delivered", total, flush=True)
        require(matched == size and not prefix.read(1), "prefix length")
    require(total == full_size and h.hexdigest() == full_hash, "wrong full stream")
    return dict(bytes=total, sha256=h.hexdigest(), prefix_bytes_compared=matched)


def reply(p, progress, total, expected, boundary=COUNT):
    lines = responses(p.stdout, progress, p)
    require(
        next(lines, None) == f"ready {total} {expected}".encode(),
        "full environment or plan mismatch",
    )
    print(now(), "Nanoda checking", expected, "remaining declarations", flush=True)
    for line in lines:
        if line == f"complete {expected}".encode():
            break
        require(re.fullmatch(rb"ok [0-9]+", line), "unrecognized response")
        i = int(line[3:])
        require(boundary <= i < total, "declaration outside tail")
        progress.record(i)
    else:
        raise RuntimeError("Nanoda stopped before completion")
    require(next(lines, None) is None and p.wait() == 0, "checker did not exit cleanly")


def write_plan(plan, ids, prefix, tail):
    n = len(prefix)
    require(0 < n < len(ids) == len(tail) and set(prefix) == {1}, "incomplete prefix")
    require(not any(tail[:n]) and set(tail) <= {0, 1}, "invalid tail bits")
    with plan.open("wb") as f:
        for idx, flag in zip(ids, prefix + tail[n:], strict=True):
            f.write(struct.pack(">IB", idx, flag))


def tail(workers):
    require(1 <= workers <= 8, "worker count")
    TAIL.mkdir(exist_ok=True)
    require(not (TAIL / "accepted.json").exists(), "tail already checked")
    info, ids, links = inventory(PROOF)
    prefix, staged = split_inputs(info, ids, links)
    save(TAIL / "inventory.json", staged)
    progress = Progress(TAIL, staged, links)
    require(not any(progress.done[:COUNT]), "tail checkpoint contains prefix successes")
    before = progress.count
    total = len(ids)
    expected = total - COUNT - before
    plan = TAIL / "plan.bin"
    write_plan(plan, ids, prefix.done, progress.done)
    start = now()
    print(
        start, "prefix", COUNT, "prior tail", before, "remaining", expected, flush=True
    )
    with (TAIL / "checker.log").open("ab") as log:
        log.write((start + "\n").encode())
        log.flush()
        with sp.Popen(
            [BIN, CFG, plan, str(workers)], stdin=sp.PIPE, stdout=sp.PIPE, stderr=log
        ) as p:
            try:
                delivery = deliver(p)
                save(TAIL / "delivery.json", dict(delivery, key=progress.key))
                reply(p, progress, total, expected)
            except BaseException:
                if p.poll() is None:
                    p.kill()
                raise
            finally:
                progress.commit()
    require(
        progress.count == total - COUNT
        and not any(progress.done[:COUNT])
        and all(progress.done[COUNT:]),
        "incomplete complement",
    )
    require(
        digest(PROOF) == info["compressed_sha256"] and digest(HEAD) == HASH,
        "input changed",
    )
    require(
        Progress(TAIL, staged, links).key == progress.key
        and digest(TOOL) == staged["tail_controller"],
        "checker or controller changed",
    )
    require(read(MANIFEST)["sources_sha256"] == source(), "proof sources changed")
    receipt = dict(
        started=start,
        finished=now(),
        workers=workers,
        identity=identity(staged),
        previous=before,
        checked_here=expected,
        tail_checked=progress.count,
        prefix_checked=prefix.count,
        checkpoints=progress.generation,
        checker_exit=p.returncode,
        delivery=delivery,
    )
    save(TAIL / "accepted.json", receipt)
    print("Tail checked", progress.count, "of", total - COUNT)


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with lock():
        tail(int(sys.argv[1]))
