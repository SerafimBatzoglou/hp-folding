"""Compare each stable address and truth table to direct compiler output."""
import sys

stream = iter(sys.stdin)
if sys.argv[1:] == ["machine"]:
    count = total = 0
    for _ in range(7):
        for t in range(7):
            assert next(stream).split() == ["T", str(t)]
            original = []
            for line in stream:
                op, *r = line.split()
                width = 2 + len(original)
                if op == "O":
                    out = width - 1 - int(r[0])
                    assert 0 <= out < width
                    break
                assert op == "G"
                a, b, f = r
                assert len(f) == 4 and set(f) <= set("01")
                original.append((width - 1 - int(a), width - 1 - int(b), f))
            else:
                raise AssertionError("missing output")
            for j, (a, b, f) in enumerate(original):
                assert 0 <= a < 2+j and 0 <= b < 2+j
                assert next(stream).split() == ["F", str(a), str(b), f]
            assert next(stream).split() == ["R", str(out)]
            total += len(original)
            count += 1
    assert next(stream, None) is None
    assert total == 260288
    print(count, "machine layouts,", total, "identical gates")
elif not sys.argv[1:]:
    count = ports = tests = 0
    for line in stream:
        tag, n, length, out = line.split()
        assert tag == "B"
        n, length, out = int(n), int(length), int(out)
        size = n + length
        assert 0 <= out < size
        for i in range(length+1):
            if i < length:
                op, a, b, f = next(stream).split()
                assert op == "G" and len(f) == 4 and set(f) <= set("01")
                a, b = int(a), int(b)
                assert 0 <= a < n+i and 0 <= b < n+i
                expected = (a, b, n+i)
                table = "".join(str(int(f[2*(k&1)+((k>>1)&1)] == str(k>>2))) for k in range(8))
            else:
                expected = (out, out, out)
                table = "01010101"
            p = next(stream).split()
            assert p == ["P", *(str(size-1-j) for j in expected), table], (count, i, p, expected, table)
            ports += 3
            tests += 8
        count += 1
    assert count == 176 + 8
    print(count, "layouts,", ports, "compiled addresses,", tests, "ternary inputs")
else:
    raise SystemExit("expected optional argument machine")
