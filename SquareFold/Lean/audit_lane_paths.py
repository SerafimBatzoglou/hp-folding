"""Exercise the verified batch test on the old single-path certificates.
Run from Lean, with SquareFold.LaneBatch built. Each emitted example is
checked in the kernel. This script makes no assertion available to the proof.
"""

from itertools import islice
from pathlib import Path
import re
import subprocess
import tempfile
from replay_projected import PATTERN, numbers, decode, unpack

PREAMBLE = """
import SquareFold.LaneBatch
import Lean
open Lean Elab Term SquareFold.Lane
partial def unhex (s : ByteArray) (i n : Nat) : Nat := Id.run do
  if n>12 then
    let k := n/2
    return (unhex s i (n-k) <<< (k*4)) + unhex s (i+n-k) k
  let mut v := 0
  for j in [i:i+n] do
    let x := s[j]!.toNat
    v := 16*v + if x < 58 then x-48 else x-87
  return v
elab "pack%" s:str : term =>
  return mkRawNatLit (unhex s.getString.toUTF8 0 s.getString.utf8ByteSize)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
"""


def sample(grouped=False):
    text = Path("SquareFold/Short18W14Part001.lean").read_text()
    text = re.sub(r"\(\.packed \d+ \[[^\]]*\]\)", unpack, text)

    def ticket(q):
        assert numbers(next(tokens)) == [len(q)]

        def read(s, l):
            op = next(tokens)
            if op.startswith(".branch"):
                (i,) = numbers(op)
                yield from read(s | 1 << i, l)
                yield from read(s, l | 1 << i)
            elif op != ".impossible":
                assert op.startswith(".leaf")
                yield q, s, l, decode(op)

        if grouped:
            yield list(read(0, 0))
        else:
            yield from read(0, 0)

    def visit(k, r, tail):
        op = next(tokens)
        if op.startswith((".dead", ".dual", ".drop")):
            return
        if op == ".fork":
            yield from visit(k - 1, r, "0" + tail)
            yield from visit(k - 1, r - 1, "1" + tail)
        elif op.startswith(".single"):
            yield from ticket(
                ("1" * r if op.endswith("true") else "0" * (k - r)) + tail
            )
        else:
            assert op.startswith(".split")
            i, j = numbers(op)
            yield from ticket("0" * i + "1" * j + tail)
            yield from ticket("1" * (r - j + 1) + "0" * (k - r - i + 1) + tail)

    for match in re.finditer(
        r"ShortRegion 14 36 18 (\d+) (\d+) \[([^\]]*)\] := by\s+apply ShortRegion.regular\s+refine ⟨(.*?), \?_⟩",
        text,
        re.S,
    ):
        k, r = map(int, match.groups()[:2])
        fixed = set(numbers(match[3]))
        tokens = iter(re.findall(PATTERN, match[4]))
        yield from visit(
            k, r, "".join("1" if i in fixed else "0" for i in range(k, 36))
        )
        assert next(tokens, None) is None


def fields(q, s, l, steps, depth=14):
    n = len(q)
    a, b = map(int, steps[:2])

    def lift(i):
        return i + n * (i < a)

    def twice(z):
        return z + (z << n)

    u, v, w = 1 << a, 1 << lift(b), 0
    for j, (op, x, y) in enumerate(zip(*[iter(steps[2:])] * 3, strict=True)):
        u |= 1 << lift(int(x))
        v |= 1 << lift(int(y))
        if op in ("swap", "slide"):
            w |= 1 << j
    assert u.bit_count() == v.bit_count() <= depth+1
    # The right ranks are taken in reverse. Pad at the low end.
    v |= (1 << (depth+1 - u.bit_count())) - 1
    assert v.bit_count() == depth+1
    return twice(int(q[::-1], 2)), twice(s), twice(l), w, u, v, 1 << (a + n)


def example(fields, answers):
    def literal(xs):
        return '(pack%"' + "".join(f"{y:032x}" for y in reversed(xs)) + '")'

    args = " ".join(literal(column) for column in zip(*fields))
    return f"example : results {len(fields)} 14 14 {args} = {literal(answers)} := by decide +kernel\n"


def run():
    assert __debug__
    batch = list(islice((fields(*row) for row in sample()), 4096))
    assert len(batch) == 4096
    tests = [example(batch, [1] * len(batch))]
    # Mix malformed paths with valid neighbors. Breaking every color,
    # deleting the left arm, or shortening the turn to zero must fail.
    changed = [list(row) for row in batch]
    for i, row in enumerate(changed):
        if i % 4:
            row[[None, 0, 4, 6][i % 4]] = 0
    tests.append(example(changed, [int(i % 4 == 0) for i in range(len(batch))]))
    # One oversized field must reject the whole batch before extraction.
    for index in (4, 5, 6):
        invalid = [list(row) for row in batch[:7]]
        invalid[3][index] |= 1 << 116
        tests.append(example(invalid, [0] * 7))
    with tempfile.TemporaryDirectory(dir="../.scratch") as tmp:
        path = Path(tmp) / "Cross.lean"
        path.write_text(PREAMBLE + "".join(tests))
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True
        )
    print(
        "4096 accepted paths, 3072 corruptions mixed with 1024 controls, 3 width violations"
    )


if __name__ == "__main__":
    run()
