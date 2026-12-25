"""Emit contiguous Lean tables with occasional unrestricted spacing trees.
With --prior, reuse an already verified prefix and overlap its last row.
"""

import argparse
from pathlib import Path
from subprocess import Popen, PIPE
from lane_sheets import compact, proof, PRELUDE, row
from make_sheets import DIR, together
from projected import encode


def generate(
    path, m, t, helper, prior=None, depth=None, part_size=16, limit=100000, size=4096
):
    assert __debug__
    d = depth or t
    group = f"Batch{m}W{t}"
    ns = f"SquareFold.Circle.Orbit.{group}"
    prev = 0
    old = None
    if prior is not None:
        old, prev = prior
    start = 0
    part = number = leaves = records = 0
    nodes = []
    batch = []
    name = None

    def flush():
        nonlocal part, nodes
        if not nodes:
            return
        mod = group + f"Tail{part:03}"
        dep = (
            group + f"Tail{part-1:03}"
            if part
            else (group + f"Part{old:03}" if old is not None else None)
        )
        data = [
            PRELUDE.replace(
                "LaneData",
                "LaneLast" + ("\npublic import SquareFold." + dep if dep else ""),
            ),
            f"\nnamespace {ns}\n",
        ]
        ranges = []
        for label, lo, body in nodes:
            data.append("\n" + body)
            ranges.append((label, lo))
        joined = together(ranges)
        if part:
            joined = f"Range.join {ranges[0][1]} total{part-1} {joined}"
        elif old is not None:
            joined = f"Range.overlap (p := prefix{old}) (q := {joined}) (by decide)"
        data.append(f"\ntheorem total{part} : Range {m} {t} 0 {start} :=\n  {joined}\n")
        if start == 1 << (2 * m):
            data.append(
                f"\ntheorem covered : AtScore {m} {t} := Range.enough total{part}\n"
            )
        data.append(f"\nend {ns}\n")
        result = "".join(data)
        out = DIR / (mod + ".lean")
        assert not out.exists() or out.read_text() == result
        if not out.exists():
            out.write_text(result)
        print(mod, len(nodes), records, leaves, start, len(result.encode()), flush=True)
        part += 1
        nodes = []

    def send():
        nonlocal number, batch
        if not batch:
            return
        label = f"gate{number}"
        nodes.append(
            (
                label,
                batch[0][1] << batch[0][0],
                proof(batch, m, d, t, "theorem " + label, compact),
            )
        )
        batch = []
        number += 1

    with path.open() as f, Popen(
        [helper.resolve()], stdin=PIPE, stdout=PIPE, text=True
    ) as proc:
        for line in f:
            assert line.endswith("\n")
            header = line.split("\t", 1)[0].split()
            k, a = map(int, header[:2])
            end = a + (1 << k)
            assert start == a
            if end <= prev:
                start = end
                continue
            if header[2] == "X" or len(batch) >= size:
                send()
                if len(nodes) >= part_size:
                    flush()
                    if part >= limit:
                        break
            if header[2] == "X":
                r = m - a.bit_count()
                assert r in (1, k)
                bits = format(a + (1 << r) - 1, f"0{2*m}b")[::-1]
                proc.stdin.write(f"{t} 0 {bits}\n")
                proc.stdin.flush()
                tree = proc.stdout.readline().strip()
                assert tree and tree != "-", bits
                leaves += tree.count(".leaf")
                label = f"gate{number}"
                nodes.append(
                    (
                        label,
                        a,
                        f"theorem {label} : Range {m} {t} {a} {end} :=\n"
                        f"  Range.last (k := {k}) (x := {a>>k}) (bit := {str(r==k).lower()})\n"
                        f"    (ticket := .packed {2*m-1} {encode(tree)}) (by decide +kernel)\n",
                    )
                )
                number += 1
            else:
                batch.append(row(line, m, d))
                leaves += line.count(".leaf")
            records += 1
            start = end
        else:
            send()
            assert start == 1 << (2 * m)
            flush()
        proc.stdin.close()
        assert proc.wait() == 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("m", type=int)
    p.add_argument("t", type=int)
    p.add_argument("helper", type=Path)
    p.add_argument("--prior", nargs=2, type=int)
    p.add_argument("--depth", type=int)
    p.add_argument("--size", type=int, default=4096)
    p.add_argument("--part-size", type=int, default=16)
    p.add_argument("--limit", type=int, default=100000)
    generate(**vars(p.parse_args()))
