"""Adversarial test of the two lifted lists on every positive block.

Run from SquareFold/Lean after lake build. Compute the reference from
literal rotations, the archived gap generator and unsplit word positions.
"""
from ast import literal_eval
from pathlib import Path
from random import Random
from subprocess import PIPE, Popen
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inserts import rows

SOURCE = """
import SquareFold.SiteComplete
open SquareFold.Units SquareFold.Cuts SquareFold.Sites SquareHP

def word (d n : ℕ) := (List.range d).map (fun i => if n.testBit i then Letter.H else Letter.P)
def blocks (d n : ℕ) (even rev : Bool) : List (List ℤ) :=
  let w := word d n
  let s := X rev (side w even)
  let t := Y rev (side w (!even))
  let A := heads s
  let B := reflect (-1) (heads t)
  let N := period w
  let o : ℤ := if rev then (d:ℤ)-1 else 0
  (A.sort (· ≤ ·)).flatMap fun a => (B.sort (· ≤ ·)).filterMap fun b =>
    let p := (a,b)
    if volume s t p = 0 then none else
      let k := destination A B p
      let shift := if boundary A B p then N else 0
      let x := lx s t N k p - shift
      let y := ly s t N k p - shift
      let l := (lifted s t N a x).sort (· ≤ ·)
      let r := (lifted t s N (-1-b) y).sort (· ≤ ·)
      some ([a+o,b+o,label A B p,k,x+o,-1-y+o,l.length,r.length] ++
        l.map (fun z => z+o) ++ r.map (fun z => -1-z+o))
#eval show IO Unit from do
  let extra : List (ℕ × ℕ) := EXTRAS
  for (d,n) in (((List.range 11).flatMap fun i =>
      (List.range (2^i)).map (fun j => (i,j))) ++ extra) do
    for even in [true,false] do
      for rev in [false,true] do
        IO.println (blocks d n even rev)
"""


def expected(word, parity):
    xs, ys, gaps = rows(word, parity)
    ring = sorted(xs + ys)
    n = len(word) + 4 + len(word) % 2
    out = []
    for k in range(len(ring)):
        order = ring[k:] + ring[:k]
        a = [g for g in order[:len(ys)] if g in xs]
        b = [g for g in reversed(order[len(ys):]) if g in ys]
        for x, y in zip(a, b, strict=True):
            if not gaps[x] or not gaps[y]:
                continue
            moved = order[len(ys)-1] == x and order[len(ys)] == y
            dest = ring.index(y) if moved else k
            start = ring[dest][0]

            def lift(v):
                return v+n if v < start else v

            left = lift(x[0]) - n*moved
            right = lift(y[0]) + n*moved
            ls = [left+(i-left) % n for i in gaps[x]]
            rs = [right-(right-i) % n for i in gaps[y]]
            assert ls == sorted(set(ls)) and rs == sorted(set(rs), reverse=True)
            assert ls[0] >= left+2*(len(x)-1)+3
            assert rs[0] <= right-2*(len(y)-1)-3
            assert all(3 <= j-i <= n-3 and (j-i) % 2 for i in ls for j in rs)
            out.append([x[0], y[0], k, dest, left, right, len(ls), len(rs)] + ls + rs)
    return sorted(out)


def extra_words():
    rng = Random(20069)
    words = ['HPHPHPHPHPP'*k for k in (2, 4, 7)]
    words += ['HHPPHPHPPHPHHPPPHPPHPPHPPHPHPHPP', 'HPP'*19, 'HPPP'*9+'PHPP'*9]
    for _ in range(64):
        d = rng.randrange(11, 49)
        density = rng.choice((0.23, 0.35, 0.52, 0.7))
        words.append(''.join('H' if rng.random() < density else 'P' for _ in range(d)))
    return [(len(w), sum(1 << i for i, c in enumerate(w) if c == 'H')) for w in words]


if __name__ == '__main__':
    assert __debug__
    extra = extra_words()
    tests = [(d, n) for d in range(11) for n in range(2**d)] + extra
    readings = blocks = moved = unequal = crossed = longest = 0
    with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE.replace('EXTRAS', repr(extra)))
        lean.stdin.close()
        for d, n in tests:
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
                    blocks += len(ref)
                    for r in ref:
                        moved += r[2] != r[3]
                        unequal += r[6] != r[7]
                        crossed += r[6]*r[7]
                        longest = max(longest, min(r[6:8]))
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{readings} readings, {blocks} blocks, {moved} moved, {unequal} unequal, '
          f'{crossed} cross pairs, longest block {longest}. All comparisons passed.')
