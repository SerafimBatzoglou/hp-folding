"""Feed independent AC-indexed packings into the Lean projection code."""
from pathlib import Path
from subprocess import Popen, PIPE
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "HPAPX"))
from source_checks import local


def build(rows):
    _, holes, color = local()
    shared = set().union(*holes)
    ids = [{tuple(r[d:d+2]): i for i, r in enumerate(rows)} for d in (0, 2, 4)]

    def lift(face, i):
        ordered = sorted(face, key=lambda p: (p[0]+2*p[1]) % 3)
        a, b, c = [(x*18+y)*3+(2 if (x, y) in shared else i) for x, y in ordered]
        return ids[2][a, c], ids[0][a, b], ids[1][b, c]

    def pack(i, down):
        return sorted(lift(face, i) for face, t in color.items() if t == down)

    u, v = [pack(i, False) for i in range(2)], [pack(i, True) for i in range(2)]
    assert len(u[0]) == 315 and len(v[0]) == 321
    for i in range(2):
        yield v[i]+u[1-i], {i}
        yield v[i][1:]+u[1-i], set()
        yield v[i]+u[1-i][1:], {i}
    yield u[0]+u[1], set()
    yield [], set()


def run():
    g = 636
    with Popen(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                "--run", "RecoveryCheck.lean"], stdin=PIPE, stdout=PIPE, text=True, cwd=here) as proc:
        rows = [tuple(map(int, proc.stdout.readline().split())) for _ in range(g)]
        cases, lines = list(build(rows)), []
        for pack, expected in cases:
            data = [0]*g
            for d in range(3):
                assert len({t[d] for t in pack}) == len(pack)
            for k, l, r in pack:
                assert rows[k][4] == rows[l][0] and rows[l][1] == rows[r][2] and rows[k][5] == rows[r][3]
                data[k] = 1+l*g+r
            lines.append(" ".join(map(str, data)))
        result, _ = proc.communicate("\n".join(lines)+"\n")
        assert proc.returncode == 0 and len(result.splitlines()) == len(cases)
    for (pack, expected), output in zip(cases, result.splitlines()):
        size, x, y = output.split()
        returned = {i for i, key in enumerate((x, y)) if key == "true"}
        assert int(size) == len(pack) and returned == expected
        assert 1-len(returned) <= 3*(g-len(pack))
    print(len(cases), "independently constructed packings projected correctly by Lean")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
