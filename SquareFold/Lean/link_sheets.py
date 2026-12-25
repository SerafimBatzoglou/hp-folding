"""Untrusted conversion of lane_links records to Lean suborder proofs."""

import argparse
from contextlib import contextmanager, nullcontext
import io, zlib
import time
from pathlib import Path
from subprocess import Popen, PIPE
from struct import Struct
from lane_sheets import encode, PRELUDE
from make_sheets import DIR, together
from projected import encode as ticket

RECORD = Struct("<Q16B15Q")
TOP = PRELUDE.replace("LaneData", "LaneRuns")


def edges(stream, wait=0, complete=lambda: False):
    while True:
        data = stream.read(RECORD.size)
        if len(data) < RECORD.size:
            if not data and (not wait or complete()):
                return
            until = time.monotonic() + wait
            while len(data) < RECORD.size and time.monotonic() < until:
                time.sleep(1)
                data += stream.read(RECORD.size - len(data))
            if len(data) != RECORD.size:
                raise EOFError("incomplete candidate stream")
        x, k, h, a, b, j, r, l, i, d, e, z, zero, y, t, _, _, *paths = RECORD.unpack(
            data
        )
        assert h or zero == (r + l > a)

        def pivot(n):
            return 1 << (n - 1) if n else 0

        cols = [k, x, h, a, b, j, r, l, i, d, e, z, 0, pivot(y), pivot(t)]
        for w, ulo, uhi, vlo, vhi in zip(*[iter(paths)] * 5, strict=True):
            cols.extend([w, ulo + (uhi << 64), vlo + (vhi << 64)])
        yield cols


def candidate(batch):
    def lit(xs):
        return '(lane%"' + encode(xs) + '")' if any(xs) else "0"

    def join(xs):
        return "⟨" + ",".join(xs) + "⟩"

    x = [lit(ys) for ys in zip(*batch, strict=True)]
    paths = [join(x[k : k + 3]) for k in (15, 18, 21)]
    return join([join(x[:2]), *x[2:12], join([*x[12:15], *paths])])


def region(batch):
    k, x = batch[0][:2]
    q, y = batch[-1][:2]
    return x << k, (y + 1) << q


def dense(batch, t):
    def path(w, u, v):
        if not u:
            assert not w and not v
            return [0] * 5
        pad = t + 1 - u.bit_count()
        assert 0 <= pad < 32
        right = v >> pad << pad
        assert v - right == (1 << pad) - 1 and right and (right & -right) > u
        origin = (u & -u).bit_length() - 1
        bits = (u | right) >> origin
        assert bits.bit_length() <= 56 and w.bit_length() <= 21
        return [bits, origin, u.bit_length() - origin, pad, w]

    def fused(columns):
        return (
            '(fused%"'
            + "!".join(
                encode(xs) if any(xs) else "" for xs in zip(*columns, strict=True)
            )
            + '")'
        )

    head = fused(
        [
            r[:1] + r[2:12] + [r[13].bit_length(), r[14].bit_length(), r[1]]
            for r in batch
        ]
    )
    paths = [fused([path(*r[i : i + 3]) for r in batch]) for i in (15, 18, 21)]
    return f"(Dense.expand {len(batch)} {head} {' '.join(paths)})"


def proof(batch, m, t, label, compact=False):
    a, b = region(batch)
    return (
        f"theorem {label} : Range {m} {t} {a} {b} := by\n"
        f"  apply Edge.proves (s := {dense(batch,t) if compact else candidate(batch)}) (n := {len(batch)}) (d := {t}) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
        f"  decide +kernel\n"
    )


class Inflate(io.RawIOBase):
    """Read a gzip candidate stream that may still be growing."""

    def __init__(self, raw):
        self.raw = raw
        self.dec = zlib.decompressobj(31)
        self.pending = b""

    def readable(self):
        return True

    def readinto(self, buf):
        while not self.pending:
            data = self.raw.read(65536)
            if not data:
                return 0
            if self.dec.eof:
                self.dec = zlib.decompressobj(31)
            self.pending = self.dec.decompress(data)
            while self.dec.unused_data:
                data = self.dec.unused_data
                self.dec = zlib.decompressobj(31)
                self.pending += self.dec.decompress(data)
        size = min(len(buf), len(self.pending))
        buf[:size] = self.pending[:size]
        self.pending = self.pending[size:]
        return size


@contextmanager
def source(path, records, m, t, start, quick_depth, end):
    if quick_depth is None and path.suffix == ".gz":
        with path.open("rb") as raw, io.BufferedReader(
            Inflate(raw), buffer_size=131072
        ) as inp:
            left = records * RECORD.size
            while left:
                chunk = inp.read(min(1048576, left))
                if not chunk:
                    raise EOFError("resume offset exceeds the available stream")
                left -= len(chunk)
            yield inp
        return
    if quick_depth is None:
        with path.open("rb") as inp:
            inp.seek(records * RECORD.size)
            yield inp
        return
    # Restart at an exact interval boundary. No previous record file is needed.
    cmd = [str(path.resolve()), "--quick", *map(str, (m, t, quick_depth, start, end))]
    with Popen(cmd, stdout=PIPE) as job:
        try:
            yield job.stdout
        finally:
            job.stdout.close()
            if job.poll() is None:
                job.terminate()


def generate(
    path,
    m,
    t,
    helper,
    size=4096,
    part_size=24,
    limit=100000,
    directory=DIR,
    resume=None,
    wait=0,
    compact=False,
    max_nodes=None,
    quick_depth=None,
    rich=None,
    lower=0,
    upper=None,
    segment="",
    rich_from=None,
):
    assert __debug__
    max_nodes = max_nodes or part_size
    assert max_nodes >= part_size
    upper = (1 << (2 * m)) if upper is None else upper
    assert 0 <= lower < upper <= 1 << (2 * m)
    assert not segment or (segment.isascii() and segment.isalpha())
    group = f"Batch{m}W{t}{segment}"
    ns = f"SquareFold.Circle.Orbit.{group}"
    start = lower
    part = number = leaves = records = orders = 0
    if resume is not None:
        for line in resume.read_text().splitlines():
            label, num, ords, recs, paths, stop, _ = line.split()
            assert label == group + f"Tail{part:03}"
            assert (directory / (label + ".lean")).is_file()
            number += int(num)
            orders, records, leaves, start = map(int, (ords, recs, paths, stop))
            part += 1
    assert lower <= start < upper
    nodes = []
    batch = []

    before = records

    def flush():
        nonlocal part, nodes, before
        before = records
        if not nodes:
            return
        mod = group + f"Tail{part:03}"
        dep = (
            group + f"Tail{part-1:03}"
            if part
            else ("LaneRich" if rich else "LaneDense" if compact else "LaneRuns")
        )
        if part and part == rich_from:
            assert rich is not None
            dep += "\npublic import SquareFold.LaneRich"
        data = [TOP.replace("LaneRuns", dep), f"\nnamespace {ns}\n"]
        ranges = []
        for label, lo, body in nodes:
            data.append("\n" + body)
            ranges.append((label, lo))
        if part:
            ranges.insert(0, (f"total{part-1}", lower))
        data.append(
            f"\ntheorem total{part} : Range {m} {t} {lower} {start} :=\n  {together(ranges)}\n"
        )
        if lower == 0 and start == 1 << (2 * m):
            data.append(
                f"\ntheorem covered : AtScore {m} {t} := Range.enough total{part}\n"
            )
        data.append(f"\nend {ns}\n")
        result = "".join(data)
        out = directory / (mod + ".lean")
        assert not out.exists() or out.read_text() == result
        if not out.exists():
            temp = out.with_suffix(".lean.part")
            temp.write_text(result)
            out.hardlink_to(temp)
            temp.unlink()
        print(
            mod,
            len(nodes),
            orders,
            records,
            leaves,
            start,
            len(result.encode()),
            flush=True,
        )
        part += 1
        nodes = []

    def send():
        nonlocal number, batch
        if not batch:
            return
        label = f"link{number}"
        nodes.append((label, region(batch)[0], proof(batch, m, t, label, compact)))
        number += 1
        batch = []

    assert not (quick_depth is not None and wait)
    with source(path, records, m, t, start, quick_depth, upper) as inp, Popen(
        [helper.resolve()], stdin=PIPE, stdout=PIPE, text=True
    ) as proc, (
        Popen([rich.resolve()], stdin=PIPE, stdout=PIPE, text=True)
        if rich
        else nullcontext()
    ) as extra:
        mid = False
        for rec in edges(inp, wait):
            k, x, h = rec[:3]
            a = x << k
            assert a == start
            end = (x + 1) << k
            assert start < end <= upper
            if not mid and (h == 127 or len(batch) >= size):
                send()
                if len(nodes) >= max_nodes or (
                    len(nodes) >= part_size and records - before >= part_size * size
                ):
                    flush()
                    if part >= limit:
                        break
            if h == 127:
                assert not mid
                r = m - x.bit_count()
                assert r in (1, k)
                bits = format(a + (1 << r) - 1, f"0{2*m}b")[::-1]
                proc.stdin.write(f"{t} 0 {bits}\n")
                proc.stdin.flush()
                tree = proc.stdout.readline().strip()
                assert tree, bits
                label = f"link{number}"
                if tree == "-":
                    from rich_sheets import rich_body

                    assert extra is not None, bits
                    body = rich_body(label, m, t, k, x, bits, helper, extra)
                    leaves += body.count(".simple ") + body.count(".rich ")
                    nodes.append((label, a, body))
                else:
                    leaves += tree.count(".leaf")
                    nodes.append(
                        (
                            label,
                            a,
                            f"theorem {label} : Range {m} {t} {a} {end} :=\n"
                            f"  Range.last (k := {k}) (x := {x}) (bit := {str(r==k).lower()})\n"
                            f"    (ticket := .packed {2*m-1} {ticket(tree)}) (by decide +kernel)\n",
                        )
                    )
                number += 1
            else:
                batch.append(rec)
                leaves += 0 if h else 3 if rec[13] else 1
            records += 1
            mid = bool(rec[9])
            if not mid:
                orders += 1
                start = end
                if start == upper:
                    send()
                    flush()
                    break
        else:
            raise EOFError(f"candidate stream ended at {start}, expected {upper}")
        if extra is not None:
            extra.stdin.close()
            assert extra.wait() == 0
        proc.stdin.close()
        assert proc.wait() == 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("m", type=int)
    p.add_argument("t", type=int)
    p.add_argument("helper", type=Path)
    p.add_argument("--size", type=int, default=4096)
    p.add_argument("--part-size", type=int, default=24)
    p.add_argument("--limit", type=int, default=100000)
    p.add_argument("--directory", type=Path, default=DIR)
    p.add_argument("--resume", type=Path, help="log of consecutive completed modules")
    p.add_argument(
        "--wait",
        type=int,
        default=0,
        help="seconds to wait for an incomplete input stream",
    )
    p.add_argument(
        "--compact", action="store_true", help="pack four natural numbers per batch"
    )
    p.add_argument(
        "--max-nodes",
        type=int,
        help="allow more small lemmas per part, subject to the usual record limit",
    )
    p.add_argument(
        "--quick-depth",
        type=int,
        help="stream from the quick generator executable at path, starting at this search depth",
    )
    p.add_argument(
        "--rich", type=Path, help="use two-ray helper for exceptional spacings"
    )
    p.add_argument("--lower", type=int, default=0, help="initial key of this segment")
    p.add_argument("--upper", type=int, help="exclusive last key of this segment")
    p.add_argument("--segment", default="", help="alphabetic namespace suffix")
    p.add_argument(
        "--rich-from", type=int, help="first part importing LaneRich on resume"
    )
    generate(**vars(p.parse_args()))
