"""Read back the actual Lean families and recheck the invariant using
the forward S105/106 generators. No replay search or ticket code imported.
"""

from ast import literal_eval
from pathlib import Path
from subprocess import PIPE, run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_inserts as plain
import check_marked_inserts as marked

SOURCE = """
import SquareFold.ReplayAlphabet
open SquareFold.Replay
def dump (m : Bool) (ns : List Node) : IO Unit := do
  IO.println ns.length
  for n in ns do
    let rows := n.rows.map fun r => (r.a,r.b,r.face,r.value)
    let feeds := (inputs m n.mode).map fun f => (f.a,f.b,f.mode,f.price)
    IO.println (n.mode,rows,feeds)
#eval dump false Plain.nodes
#eval dump true Marked.nodes
"""


def gaps(a, signed):
    return tuple((abs(k), int(k < 0)) if signed else k for k in a)


def convert(r, signed):
    a, (b, (f, v)) = r
    return (f - 2 if f >= 6 else f, gaps(a, signed), gaps(b, signed)), v


def dominates(out, target):
    cover = dict(out)
    for (f, x, y), v in out.items():
        if f < 4:
            for i in range(f):
                if i & f == i:
                    cover[i, x, y] = max(v, cover.get((i, x, y), -100))
    return all(cover.get(k, -100) >= v for k, v in target.items())


def audit(states, signed):
    bank = [
        (mode, dict(convert(r, signed) for r in data), feeds)
        for mode, (data, feeds) in states
    ]
    edges = tails = 0
    for mode, r, feeds in bank:
        if mode == 3:
            r = None
        else:
            assert max(r.values()) >= (-2 if mode == 1 and not signed else -1)
        flipped = mode in (1, 2)
        for a, (b, (i, w)) in feeds:
            x, y = gaps(a, signed), gaps(b, signed)
            switch = flipped != (i in (1, 2))
            extra = w - 2 - len(x) * len(y)
            if signed:
                out = marked.step(r, x, y, extra, switch)
            else:
                out = {k: v - extra for k, v in plain.step(r, x, y, switch).items()}
            if i == 4:
                assert max(out.values()) >= -1, (mode, r, a, b, i, w)
                tails += 1
            else:
                assert any(k == i and dominates(out, t) for k, t, _ in bank), (
                    mode,
                    r,
                    a,
                    b,
                    i,
                    w,
                    out,
                )
                edges += 1
    print(
        "Marked" if signed else "Unmarked",
        len(bank),
        "states,",
        edges,
        "feeds,",
        tails,
        "tails.",
    )


if __name__ == "__main__":
    assert __debug__
    result = run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        text=True,
        input=SOURCE,
        stdout=PIPE,
        check=True,
    )
    lines = iter(result.stdout.splitlines())
    for signed in (False, True):
        audit([literal_eval(next(lines)) for _ in range(int(next(lines)))], signed)
    assert next(lines, None) is None
