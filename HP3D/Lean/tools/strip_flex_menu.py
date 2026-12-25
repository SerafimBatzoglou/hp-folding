"""Serialize moves for the seven strip searches, without a trusted geometry step.

Each index names one prospective Lean record without its signed fee. The
checker derives the history and the fee conditions independently.
"""

from functools import cache
from itertools import combinations
from pathlib import Path
import re
import sys

from strip_burst_data import BASE, read


def slots():
    text = (BASE / "StripFlexSlots.lean").read_text()
    blocks = {(int(j), int(k)): int(v, 16) for j, k, v in re.findall(
        r"def chunk(\d+)_(\d+) : ℕ := 0x([0-9a-f]+)", text)}
    for j, n in re.findall(r"def page(\d+) : Index := ⟨(\d+),", text):
        for k in range(int(n)):
            bits = (blocks[int(j), k//48] >> (169*(k%48))) % (1 << 169)
            d, mask = divmod(bits, 8192)
            yield int(j), k, d, mask


def usual(rows):
    changes = [{} for _ in range(113)]
    for j, k, d, mask in slots():
        _, size, _, *allowed = rows[j]
        assert mask in allowed
        for i in range(size-1):
            tail = size-2-i
            if not ((mask >> tail) & 1):
                continue
            for pair in range(4):
                v = (((mask >> (tail+1)) * 4 + pair) << tail) + mask % (1 << tail)
                premium = 0 if pair == 3 else (d >> (12*i+3+3*pair)) & 7
                gain = max(2-pair.bit_count(), premium) - 1
                code = 395 + (k << 18) + (i << 29)
                for x in (0, 1):
                    w = 2*v+x
                    if changes[j].get(w, (-2,))[0] < gain:
                        changes[j][w] = gain, code
    for j in range(113):
        _, size, _, *allowed = rows[j]
        for mask in allowed:
            for x in (0, 1):
                yield size, 2*mask+x, j, j, -1, 0, 0
            for pair in range(4):
                v = 4*mask+pair
                gain = 1-pair.bit_count()
                if changes[j].get(v, (-2,))[0] < gain:
                    changes[j][v] = gain, 394
        for v, (gain, code) in sorted(changes[j].items()):
            yield size+1, v, j, j, -1, gain, code


@cache
def expand(m, allowed):
    """Keep the best gain and its joined adjacencies for each flexible end."""
    out = {}
    for extra in range(5 if m else 1):
        b = m+extra
        for joins in combinations(range(b-1), extra):
            mask = sum(1 << i for i in joins)
            for w in range(1 << b):
                v = 0
                for i in range(b):
                    x = (w >> (b-1-i)) & 1
                    if i and mask & (1 << (i-1)):
                        v |= 1
                    else:
                        v = 2*v+x
                if v in allowed:
                    gain = v.bit_count() - w.bit_count()
                    if out.get((b, w), (-100,))[0] < gain:
                        out[b, w] = gain, mask
    return out


def arches(rows):
    for j in range(113, 175):
        _, size, _, *allowed = rows[j]
        full = max(allowed)
        m = full.bit_count()
        z = size-1-m
        tail = z if full and not full & 1 else 0
        assert full == ((1 << m)-1) << tail
        choices = tuple(a >> tail for a in allowed)
        for (b, w), (gain, mask) in sorted(expand(m, choices).items()):
            n = b+z
            assert n <= 27
            if b == m:
                code = 0
            else:
                code = 396 + (n << 18) + (mask << (23+z-tail))
            for x in (0, 1):
                yield n+1, 2*(w << tail)+x, j, j, -1, gain, code


def crossings(_rows):
    text = (BASE / "StripFlexTriples.lean").read_text()
    pattern = r"⟨(true|false),(\d+),(\d+),(\d+),⟨(\d+),(\d+),(\d+),0,0x([0-9a-f]+),0⟩⟩"
    kept = {}
    for k, (p, a, b, g, row, n, _, bits) in enumerate(re.findall(pattern, text)):
        assert int(row) == 1446+k
        v = int(bits, 16)
        while v:
            w = (v & -v).bit_length()-1
            v &= v-1
            key = int(n), w, int(a), int(b), int(p == "true")
            if kept.get(key, (-100,))[0] < int(g):
                kept[key] = int(g), 350+k
    assert len(kept) == 17455
    for (n, w, a, b, p), (gain, code) in sorted(kept.items()):
        for x in (0, 1):
            yield n+1, 2*w+x, a, b, p, gain, code


def emit(geometry, target):
    with geometry.open() as f:
        rows, _ = read(f)
    with target.open("w") as out:
        for make in (crossings, usual, arches):
            total = 0
            for length, word, src, dest, side, gain, code in make(rows):
                assert 3 <= length <= 28 and 0 <= word < (1 << length)
                assert code < (1 << 50)
                print(length, word, src, dest, side, gain, code, file=out)
                total += 1
            print(make.__name__, total, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    emit(Path(sys.argv[1]), Path(sys.argv[2]))
