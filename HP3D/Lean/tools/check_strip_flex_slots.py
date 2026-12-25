"""Independent decoding of packed masks, skipped positions and endpoint payments."""

from pathlib import Path
import re
import retained

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "Lean/HP3D/StripFlexSlots.lean"


def check(text):
    rows = retained.catalogue()
    raw = (ROOT / "endpoint_credits.txt").read_text().splitlines()
    table = {}
    for line in raw[1:]:
        j, m, i, *cost = map(int, line.split())
        table[j, m, i] = cost
    assert len(table) == int(raw[0]) == 47658
    blocks = {(int(j), int(k)): int(v, 16) for j, k, v in re.findall(
        r"def chunk(\d+)_(\d+) : ℕ := 0x([0-9a-f]+)", text)}
    pages = re.findall(r"def page(\d+) : Index := ⟨(\d+),", text)
    assert len(pages) == 113
    positions = set()
    words = payments = premium = 0
    for j, (label, size) in enumerate(pages):
        assert int(label) == j
        k, accepted = rows[j]
        n = k - 1
        seen = set()
        for q in range(int(size)):
            slot = (blocks[j, q//48] >> (169*(q%48))) % (1 << 169)
            d, mask = divmod(slot, 8192)
            bits = f"{mask:0{n}b}"
            assert len(bits) == n
            m = int(bits[::-1], 2)
            assert m not in seen and m in accepted
            seen.add(m)
            words += 1
            for i, bit in enumerate(bits):
                digit = (d >> (12*i)) % 4096
                if bit == "0":
                    assert digit == 1
                    continue
                assert digit % 8 == 6
                positions.add((j, m, i))
                cost = table[j, m, i]
                for pair in range(4):
                    pair_bits = f"{pair:02b}"
                    v = int(bits[:i] + pair_bits + bits[i+1:], 2)
                    r = n-1-i
                    a, b = divmod(v, 2**r)
                    recompressed = (2*(a//4)+1)*2**r + b
                    assert recompressed == mask and a%4 == pair
                    expected = 1-pair_bits.count("1") + (cost[pair] if pair<3 else 0)
                    actual = max(pair_bits.count("0"), (digit >> (3+3*pair))%8)-1
                    assert actual == expected
                    payments += 1
                    premium += actual > 1-pair_bits.count("1")
            assert d >> (12*n) == 0
        assert seen == set(accepted)
    assert positions == set(table)
    return words, len(positions), payments, premium


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = SOURCE.read_text()
    print("words, positions, payments, premium", check(src))
    block = re.search(r"def chunk0_0 : ℕ := 0x([0-9a-f]+)", src)
    # Change a mask, the declared mode, and an actual positive-arc bid.
    x = int(block[1], 16)
    bit = next(i for i in range(4) if (x >> (169*i))%8192 == 2)
    for change in (1, 1<<13, 1<<(169*bit+16)):
        try:
            check(src[:block.start(1)] + f"{x ^ change:x}" + src[block.end(1):])
        except AssertionError:
            continue
        raise AssertionError("mutation accepted")
    print("three corruptions rejected")
