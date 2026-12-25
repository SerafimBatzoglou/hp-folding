"""Compare emitted circuit answers with direct integer comparisons and first-flag decoding."""
import sys

stream = iter(sys.stdin)
count = 0
for maximize in (False, True):
    for u, v in ((1, 1), (5, 2), (7, 3), (3, 7), (121, 100)):
        for seed in range(16):
            tag, mode, a, b, s, cost, bits = next(stream).split()
            assert (tag, mode, int(a), int(b), int(s)) == ("C", str(maximize).lower(), u, v, seed)
            assert int(cost) <= 8
            expected = ""
            for value in range(16):
                ok = (u*seed <= v*value) if maximize else (u*value <= v*seed)
                expected += str(int(ok))
                count += 1
            assert bits == expected

for table in range(16):
    tag, t, cost, bits = next(stream).split()
    assert tag == "L" and int(t) == table and int(cost) == 17
    expected = ""
    for mask in range(16):
        first = (mask & -mask).bit_length()-1 if mask else 0
        expected += str((table >> first) & 1)
    assert bits == expected
assert next(stream, None) is None
print(f"{count} scaled comparisons and 256 length-selector cases")
