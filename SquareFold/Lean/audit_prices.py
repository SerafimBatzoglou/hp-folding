"""Compare the two Lean price sums with the actual insertion plans.

The Python generators suppress empty plans. Recover which rotations emit
a plan by inspecting surviving base pairs, the opening and the gap sizes.
The comparison allows score two for every cut, as in the theorem.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import inserts
import marked_inserts

SOURCE = """
import SquareFold.CapPrice
open SquareFold.Units SquareFold.Cuts SquareHP
def word (n : ℕ) := (List.range 12).map (fun i => if n.testBit i then Letter.H else Letter.P)
def row (n : ℕ) (even : Bool) : List (List ℤ) :=
  let s := side (word n) even
  let t := side (word n) (!even)
  let a := armA false s
  let b := armB false t
  (a.sort (· ≤ ·)).flatMap fun x => (b.sort (· ≤ ·)).map fun y =>
    let p := (x,y)
    [label a b p,destination a b p,tableBase false s t false p,tableBase false s t true p,
      insertion false s t 2 p,insertion false s t (-1) p]
#eval show IO Unit from do
  for n in [:4096] do
    for even in [true,false] do
      IO.println (row n even)
"""


def emitted(ring, b, p, gaps, n, marked):
    def xy(k):
        return ring[k-1][0]%2 == p and ring[k][0]%2 != p

    def block(x, y):
        return bool(gaps[x] and gaps[y])

    if xy(0) and block(ring[-1], ring[0]):
        return True
    left = [g for g in ring[:b] if g[0]%2 == p]
    right = [g for g in reversed(ring[b:]) if g[0]%2 != p]
    assert len(left) == len(right)
    if not left:
        return False
    if marked or len(left) > 1:
        return True
    x, y = left[0], right[0]
    return (y[0]-x[0])%n > 2*(len(x)+len(y)-2) or (not xy(b) and block(x,y))


def compare(w, p, data, stats):
    X, Y, gaps = inserts.rows(w,p)
    ring = sorted(X+Y)
    assert len(data) == len(X)*len(Y)
    for marked, source in enumerate((inserts, marked_inserts)):
        bills = [0]*len(ring)
        for c, k, base, tagged, more, less in data:
            bills[c] += tagged if marked else base
            bills[k] += less if marked else more
        stream = iter(source.plans(w,p))
        for c, cost in enumerate(bills):
            seq = ring[c:] + ring[:c]
            plan = emitted(seq, len(Y), p, gaps, len(w)+4, marked)
            score = next(stream)[0] if plan else 0
            assert cost <= 2*max(2,score)+1, (w,p,marked,seq,cost,score)
            stats[0] += 1
            stats[1] += plan
            stats[2] += cost > 5
            stats[3] += cost == 2*max(2,score)+1
        assert next(stream, None) is None


if __name__ == '__main__':
    assert __debug__
    stats = [0]*4
    with Popen(['lake','env','lean','-DwarningAsError=true','--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for n in range(4096):
            w = ''.join('H' if (n>>i)&1 else 'P' for i in range(12))
            for p in (0,1):
                raw = lean.stdout.readline()
                assert raw.startswith('['), raw
                compare(w,p,literal_eval(raw),stats)
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{stats[0]} cut comparisons. {stats[1]} emitted plans, '
          f'{stats[2]} requiring more than score two, {stats[3]} tight. All passed.')
