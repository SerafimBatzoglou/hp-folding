"""Compare Lean's five executable openings to the archived S59 renderer.
Run from SquareFold/Lean with python3 audit_openings.py.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import PIPE, run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from hook_pairs import draw, V

SOURCE = """
import SquareFold.DrawingRoot
open SquareFold.Drawing SquareFold.Drawing.Opening

def sample {f : ℕ} {c R : ℤ} (o : Opening f c) (hr : 0 < R) (orr : R%2=1) : IO Unit := do
  let p := close f hr orr
  IO.println ((List.range (R+c).toNat).map fun i => o.circuit p i)

def runSamples (a R : ℤ) : IO Unit := do
  if h : 0 < a ∧ a%2 = 1 ∧ 0 < R ∧ R%2 = 1 then
    let s := sideways h.1 h.2.1
    let v := vertical h.1 h.2.1
    sample (single h.1 h.2.1) h.2.2.1 h.2.2.2
    sample s.toOpening h.2.2.1 h.2.2.2
    sample v.toOpening h.2.2.1 h.2.2.2
    sample (s.toOpening.flip (by unfold valid; decide)) h.2.2.1 h.2.2.2
    sample (v.toOpening.flip (by unfold valid; decide)) h.2.2.1 h.2.2.2

#eval do
  for i in [:20] do
    for j in [:20] do
      runSamples (2*i+1) (2*j+1)
"""


def compare(pts, a, rem, digit):
    r = 2 if digit else 0
    n = a + rem + r
    s = -1 if digit in (1, 7) else 1
    x, y, z = (rem, n-2, 0) if s == -1 else (0, rem+r, rem)
    out = V if digit in (6, 7) else (2 if digit else 3)
    reference, claims = draw("H"*n, [(s, x, y, z, 0, a, r, "opening", out)], True)
    assert pts == [(u + (s < 0), v) for u, v in reference], (a, rem, digit)
    assert len(set(pts)) == n
    assert all(abs(u-x1)+abs(v-y1) == 1
               for (u,v),(x1,y1) in zip(pts, pts[1:]+pts[:1]))
    if a >= 5:
        claims.append(((x-s) % n, (y+s) % n))
    paid = {tuple(sorted((i,j))) for i,j in claims if 1 < (i-j) % n < n-1}
    rungs = (a > 1) + (rem > 1) if r else int(a > 1 and rem > 1)
    assert len(paid) == rungs + (a >= 5)
    for i,j in paid:
        u,v = pts[i]
        p,q = pts[j]
        assert abs(p-u)+abs(q-v) == 1
    return len(paid)


if __name__ == "__main__":
    assert __debug__
    result = run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                 text=True, input=SOURCE, stdout=PIPE, check=True)
    lines = iter(result.stdout.splitlines())
    total = sum(compare(literal_eval(next(lines)), a, rem, digit)
                for a in range(1,40,2) for rem in range(1,40,2)
                for digit in (0,2,6,1,7))
    assert next(lines, None) is None
    print("2000 opening and closure comparisons,", total, "noncovalent claims.")
