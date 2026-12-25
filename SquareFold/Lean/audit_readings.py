"""Compare the actual word-based row construction with switch_ends.py.

Each comparison uses the archived lists before the circular split and
end charges. Both priority bills must agree, including switch losses.
"""
from ast import literal_eval
from pathlib import Path
from random import Random
from subprocess import PIPE, Popen
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from switch_ends import alignment, row, thin
from bilateral import groups

SOURCE = """
import SquareFold.AlignmentBridge
open SquareFold.Alignment SquareFold.Units SquareHP

def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)

def display (r : Reading ℤ ℤ) (sign : ℤ) : List (List ℤ) :=
  (SquareFold.Alignment.row r.order).map fun x =>
    [x.center*sign,(x.partner.map (· * sign)).getD (-1),x.rank]

def flaggedSites (r : Reading ℤ ℤ) (sign : ℤ) : List ℤ :=
  (pieces r.order).filterMap fun p =>
    if r.flagged p then (ys p.run).getLast?.map (· * sign) else none

def sampleRow (d n : ℕ) (even : Bool) : List (List ℤ) :=
  let w := word d n
  let s := side w even
  let t := side w (!even)
  if e : Disjoint s t then
    if h : units t < units s then
      let A := reading e h false
      let B := reading e h true
      [A.countFlags,B.countFlags,directions e h true,directions e h false] ::
        flaggedSites A 1 :: flaggedSites B (-1) :: (display A 1 ++ display B (-1))
    else []
  else []

#eval show IO Unit from do
  let tests : List (ℕ × ℕ × Bool) := TESTS
  for (d,n,k) in tests do
    IO.println (sampleRow d n k)
"""


def sample():
    rng = Random(69200)
    masks = [(d, n) for d in range(10) for n in range(2**d)]
    for _ in range(400):
        d = rng.randrange(10, 41)
        masks.append((d, rng.randrange(2**d)))
    for d, n in masks:
        for p in (0, 1):
            x, y = [[i for i in range(k, d, 2) if n >> i & 1] for k in (p, 1-p)]
            centers = thin(x)
            if len(centers) > len(groups(y)) > 0:
                yield (d, n, p), centers, y


def expected(centers, y):
    a, b = row(centers, y, 1), row(centers, y, -1)
    flags = [sum(bool(t[3]) for t in r) for r in (a, b)]
    bills = [sum(x[2] for k in range(len(a)) for x in alignment(a, b, k, u))
             for u in (0, 1)]
    size = len(groups(y))
    lower = 2*len(a)*(len(y)+2*size)-4*size**2+flags[0]*flags[1]
    assert min(bills) >= lower
    sites = [[t[-1] for _, t, _, f in r if f] for r in (a, b)]
    return [flags+bills] + sites + [[x[0], t[-1] if t else -1, rank]
                            for x, t, rank, _ in a+b]


if __name__ == '__main__':
    assert __debug__
    tests = list(sample())
    checked = flags = both = differing = shifts = 0
    for off in range(0, len(tests), 192):
        batch = tests[off:off+192]
        arg = ','.join(f'({d},{n},{"true" if p == 0 else "false"})'
                       for (d, n, p), _, _ in batch)
        with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                   text=True, stdin=PIPE, stdout=PIPE) as lean:
            lean.stdin.write(SOURCE.replace('TESTS', '['+arg+']'))
            lean.stdin.close()
            for info, centers, y in batch:
                raw = lean.stdout.readline()
                assert raw.startswith('['), raw
                actual = literal_eval(raw)
                ref = expected(centers, y)
                assert actual == ref, (info, centers, y, actual, ref)
                checked += 1
                flags += max(ref[0][:2]) > 0
                both += min(ref[0][:2]) > 0
                differing += ref[0][2] != ref[0][3]
                shifts += 2*len(centers)
            assert not lean.stdout.read() and lean.wait() == 0
    print(f'{checked} unequal inputs, {shifts} shifts counting priorities, '
          f'{flags} with flags, {both} flagged both ways, {differing} differing bills. '
          'All comparisons passed.')
