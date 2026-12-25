"""Check absolute paired sites by rotating the archived grouping directly.

Run from SquareFold/Lean after lake build. Includes odd lengths, reversal,
both X parities, empty cuts, doubled tips, cap contacts and overlaps.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inserts import rows

SOURCE = """
import SquareFold.SiteBase
open SquareFold.Units SquareFold.Cuts SquareFold.Sites SquareHP

def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)
def row (d n : ℕ) (even rev : Bool) : List (List ℤ) :=
  let w := word d n
  let s := X rev (side w even)
  let t := Y rev (side w (!even))
  let a := heads s
  let b := reflect (-1) (heads t)
  let N := period w
  let o : ℤ := if rev then (d:ℤ)-1 else 0
  (a.sort (· ≤ ·)).flatMap fun x => (b.sort (· ≤ ·)).map fun y =>
    let p := (x,y)
    let k := label a b p
    [k,rx s t k p,ry s t k p,lx s t N k p + o,-1-ly s t N k p + o,
      tx s t N k p + o,-1-ty s t N k p + o,
      if opens a b p then 1 else 0,if overlap s t x (-1-y) then 1 else 0,
      capCost s t x (-1-y)]
#eval show IO Unit from do
  for d in [:11] do
    for n in [:2^d] do
      for even in [true,false] do
        for rev in [false,true] do
          IO.println (row d n even rev)
"""


def expected(word, parity):
    xs, ys, _ = rows(word, parity)
    ring = sorted(xs + ys)
    n = len(word) + 4 + len(word) % 2
    result = []
    for k in range(len(ring)):
        order = ring[k:] + [tuple(i+n for i in g) for g in ring[:k]]
        a = [(i, g) for i, g in enumerate(order) if i < len(ys) and g[0] % 2 == parity]
        b = [(i, g) for i, g in enumerate(order) if i >= len(ys) and g[0] % 2 != parity]
        assert len(a) == len(b)
        for j, ((i, x), (h, y)) in enumerate(zip(a, reversed(b))):
            assert x[0] < y[0] < x[0]+n
            assert j+1 == len(a) or x[-1] < y[-1]
            if j:
                assert x[0] >= a[j-1][1][-1]+2 and y[0] <= b[-j][1][-1]-2
            caps = int(y[-1]-x[-1] == 1) + int(x[0]+n-y[0] == 1)
            result.append([k, i, -h, x[0], y[0], x[-1], y[-1],
                           int(j == 0), int(x[-1] >= y[-1]), caps])
    assert len(result) == len(xs)*len(ys)
    return sorted(result)


if __name__ == '__main__':
    assert __debug__
    readings = pairs = overlaps = caps = wrapped = 0
    with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for d in range(11):
            for n in range(2**d):
                w = ''.join('H' if n >> i & 1 else 'P' for i in range(d))
                for parity in (0, 1):
                    for rev in (False, True):
                        raw = lean.stdout.readline()
                        assert raw.startswith('['), raw
                        actual = sorted(literal_eval(raw))
                        p = parity ^ ((d-1) % 2 if rev else 0)
                        ref = expected(w[::-1] if rev else w, p)
                        assert actual == ref, (w, parity, rev, actual, ref)
                        readings += 1
                        pairs += len(ref)
                        overlaps += sum(r[8] for r in ref)
                        caps += sum(r[9] for r in ref)
                        wrapped += sum(r[3] < d <= r[4] for r in ref)
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{readings} readings, {pairs} pairs, {wrapped} straddling the padding, '
          f'{overlaps} overlaps, {caps} unit caps. All comparisons passed.')
