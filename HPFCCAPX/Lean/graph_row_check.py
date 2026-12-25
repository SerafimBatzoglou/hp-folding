"""Check the fixed symbol order, normalization counts and expanded predicate bits."""
from pathlib import Path
import subprocess


def main():
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "GraphRowCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    symbols = fields = bits = tables = 0
    for line in raw.splitlines():
        tag, *data = line.split()
        if tag == "symbol":
            i, digits = data
            assert digits == format(int(i), "04b")[::-1]
            symbols += 1
        elif tag == "dims":
            n, m, count, edges, size = map(int, data)
            assert (count, edges) == (n, m)
            assert size == 2 * m + n * (1 + (m // n if n else 0))
            fields += 1
        else:
            assert tag == "table"
            mask, output = (p.removeprefix("A") for p in data)
            assert len(output) == 256 * (len(mask) // 4)
            for edge in range(len(mask) // 4):
                for x in range(16):
                    pos = 16 * (edge // 4) + x
                    passed = pos < len(mask) and mask[pos] == "1"
                    expected = (x >> (edge % 4)) & 1
                    for y in range(16):
                        index = 256 * edge + 16 * x + y
                        assert (output[index] == "1") == (passed and expected == (y & 1))
                        bits += 1
                tables += 1
    assert (symbols, fields, tables) == (16, 56, 117)
    print(f"{symbols} symbols, {fields} headers, {tables} predicate tables, {bits} checked bits")


if __name__ == "__main__":
    main()
