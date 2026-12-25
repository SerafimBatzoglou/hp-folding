"""Convert a range of lane_orders rows to a Lean module.
Each part states its exact interval. A join requires exact adjacency.
"""

import argparse
from itertools import islice
from pathlib import Path
from lane_sheets import row, bounds, proof, compact, PRELUDE

DIR = Path(__file__).parent / "SquareFold"


def together(ranges):
    if len(ranges) == 1:
        return ranges[0][0]
    mid = len(ranges) // 2
    return f"(Range.join {ranges[mid][1]} {together(ranges[:mid])} {together(ranges[mid:])})"


def generate(path, m, t, skip, limit, size=4096, depth=None):
    assert __debug__
    d = depth or t
    group = f"Batch{m}W{t}"
    ns = f"SquareFold.Circle.Orbit.{group}"
    start = 0
    with path.open() as inp:
        for part in range(skip + limit):
            mod = f"{group}Part{part:03}"
            prev = f"{group}Part{part-1:03}"
            out = DIR / (mod + ".lean")
            if part < skip:
                assert out.is_file()
                for line in islice(inp, 16 * size):
                    k, x = line.split(None, 2)[:2]
                    start = int(x) + (1 << int(k))
                continue
            pre = PRELUDE.replace("LaneData", prev if part else "LaneData")
            data = [pre, f"\nnamespace {ns}\n"]
            ranges = [(f"prefix{part-1}", 0)] if part else []
            records = leaves = 0
            for j in range(16):
                batch = []
                for line in islice(inp, size):
                    assert line.endswith("\n"), "partial line"
                    r = row(line, m, d)
                    assert bounds(r)[0] == start
                    start = bounds(r)[1]
                    leaves += line.count(".leaf")
                    batch.append(r)
                if not batch:
                    break
                records += len(batch)
                name = f"rows{part*16+j}"
                ranges.append((name, bounds(batch[0])[0]))
                data.append("\n" + proof(batch, m, d, t, "theorem " + name, compact))
            done = start == 1 << (2 * m)
            assert records and (records == size * 16 or done), "incomplete part"
            data.append(
                f"\ntheorem prefix{part} : Range {m} {t} 0 {start} :=\n  {together(ranges)}\n"
            )
            if done:
                data.append(
                    f"\ntheorem covered : AtScore {m} {t} := Range.enough prefix{part}\n"
                )
            data.append(f"\nend {ns}\n")
            result = "".join(data)
            assert not out.exists() or out.read_text() == result
            if not out.exists():
                out.write_text(result)
            print(mod, records, leaves, start, len(result.encode()), flush=True)
            if done:
                break


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("m", type=int)
    p.add_argument("t", type=int)
    p.add_argument("--skip", type=int, default=0)
    p.add_argument("--limit", type=int, default=1)
    p.add_argument("--size", type=int, default=4096)
    p.add_argument("--depth", type=int)
    generate(**vars(p.parse_args()))
