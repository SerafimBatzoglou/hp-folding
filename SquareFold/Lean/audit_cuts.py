"""Check representative pairs, openings and transfers against literal rotations.

Run from SquareFold/Lean after lake build. Uses the manuscript's site grouping
and gap owner routine. Gives each ordered pair its cut by physically rotating
the list, with no use of rank formulas. Checks both arm orders and directions.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inserts import rows
from bilateral import price

SOURCE = """
import SquareFold.BlockTransfer
open SquareFold.Units SquareFold.Cuts SquareHP
def word (n : ℕ) := (List.range 12).map (fun i => if n.testBit i then Letter.H else Letter.P)
def row (n : ℕ) (even rev : Bool) : List (List ℤ) :=
  let s := side (word n) even
  let t := side (word n) (!even)
  let a := armA rev s
  let b := armB rev t
  let offset : ℤ := if rev then 11 else 0
  (a.sort (· ≤ ·)).flatMap fun x => (b.sort (· ≤ ·)).map fun y =>
    let p := (x,y)
    [p.1+offset,p.2+offset,price rev s t p,touches rev s t p,
      outY rev s t p.1,outX rev s t p.2,label a b p,
      if opens a b p then 1 else 0,destination a b p]
#eval show IO Unit from do
  for n in [:4096] do
    for even in [true,false] do
      for rev in [false,true] do
        IO.println (row n even rev)
"""


def expected(word, p):
    X, Y, gaps = rows(word, p)
    ring = sorted(X+Y)
    b = len(Y)
    result = []
    for c in range(len(ring)):
        order = ring[c:] + ring[:c]
        left = [g for g in order[:b] if g in X]
        right = [g for g in reversed(order[b:]) if g in Y]
        for i, (g, h) in enumerate(zip(left, right, strict=True)):
            moved = g == order[b-1] and h == order[b]
            edges = sum(abs(x-y) == 1 for x in g for y in h)
            result.append([g[0], h[0], price(g, h), edges,
                           len(gaps[g]), len(gaps[h]), c, int(i == 0),
                           (c+b) % len(ring) if moved else c])
    assert len(result) == len(X)*len(Y)
    return sorted(result)


if __name__ == '__main__':
    assert __debug__
    readings = pairs = moves = positive_moves = 0
    with Popen(['lake','env','lean','-DwarningAsError=true','--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for n in range(4096):
            w = ''.join('H' if (n >> i) & 1 else 'P' for i in range(12))
            for even in (True, False):
                for rev in (False, True):
                    raw = lean.stdout.readline()
                    assert raw.startswith('['), raw
                    actual = sorted(literal_eval(raw))
                    ref = expected(w[::-1] if rev else w, int(even == rev))
                    assert actual == ref, (w, even, rev, actual, ref)
                    readings += 1
                    pairs += len(ref)
                    moves += sum(r[6] != r[8] for r in ref)
                    positive_moves += sum(r[6] != r[8] and min(r[4:6]) > 0 for r in ref)
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{readings} readings, {pairs} pairs, {moves} transfers, '
          f'{positive_moves} with nonempty blocks. All comparisons passed.')
