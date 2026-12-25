"""Cross-check the signed lists emitted by the Lean compiler fixture."""
from pathlib import Path
from subprocess import check_output


def spans(edge, active):
    if edge == "ac":
        return [(1, 2), (2, 3)] if active else []
    return [(0, 1), (3, 4), (4, 5), (5, 6)] if active else [(0, 4), (4, 6)]


def expected(edge, offset):
    for packet in range(4):
        for bit in range(2):
            x = (packet + bit + offset) % 4
            a, b = x & 1, x >> 1
            active = {"ab": {a, 2+b}, "bc": {3-a, 4+b}, "ac": {a, 2, 3, 4+b}}[edge]
            for test in range(6):
                base = 216*bit + 36*test
                rows = list(range(base+1, base+36, 2))
                turns = dict(spans(edge, test in active))
                for u in range(6):
                    yield from rows[3*u:3*u+3]
                    if u+1 in turns.values():
                        start = next(i for i, end in turns.items() if end == u+1)
                        loop = rows[3*start:3*(u+1)]
                        yield from (-i for i in reversed(loop))
                        yield from loop


def check_turns(stream, edge):
    # Recover directed reversals from consecutive signed tags.
    # Each test has 18 chronological rows. Packet lengths are
    # constant because every bit activates a fixed number of tests.
    length = 312 if edge == 2 else 600
    assert len(stream) == 4*length
    turns = 0
    for z in range(4):
        packet = stream[length*z:length*(z+1)]
        seen = []
        for u, v in zip(packet, packet[1:]):
            if u != -v:
                continue
            row = (abs(u)-1)//2
            if row % 18 == (2 if u > 0 else 3):
                seen.append((row//18, u > 0))
        want = []
        for bit in range(2):
            x = (z+bit+edge) % 4
            a, b = x & 1, x >> 1
            tests = [[a, 2+b], [3-a, 4+b], [a, 2, 3, 4+b]][edge]
            want.extend((6*bit+t, edge != 2) for t in tests)
        assert seen == want
        turns += len(seen)
    return turns


def main():
    text = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                         "-DwarningAsError=true", "--run", "CompilerCheck.lean"],
                        text=True, cwd=Path(__file__).resolve().parent)
    actual = [list(map(int, line.split())) for line in text.splitlines()]
    target = [list(expected(edge, i)) for i, edge in enumerate(["ab", "bc", "ac"])]
    target += [list(range(2, 433, 2))*4 for _ in range(7)]
    assert len(actual) == len(target)
    for k, (xs, ys) in enumerate(zip(actual, target)):
        assert len(xs) == len(ys), (k, len(xs), len(ys))
        for j, (x, y) in enumerate(zip(xs, ys)):
            assert x == y, (k, j, x, y)
    turns = sum(check_turns(actual[i], i) for i in range(3))
    print(len(actual), "strands,", sum(map(len, actual)), "signed visits,",
          turns, "cut-1 reversals match")


if __name__ == "__main__":
    main()
