"""Compare the Lean backward scan to the archived forward stack scan.

Run from SquareFold/Lean after building SquareFold.TokenSlope. Separate
artificial physical positions keep tokens distinct and preserve order.
Both signs are checked, including the rotation after a tied minimum.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import PIPE, Popen
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from restore_centers import slots

SOURCE = """
import SquareFold.TokenSlope
open SquareFold.Alignment

def tokensFor (d mask : ℕ) : List (ℕ ⊕ ℕ) :=
  (List.range d).map fun i => if mask.testBit i then .inl i else .inr i

def table (l : List (ℕ ⊕ ℕ)) : List (List ℤ) :=
  (row l).map fun s =>
    [s.center, (s.partner.map Int.ofNat).getD (-1), s.rank]

#eval show IO Unit from do
  for d in [:14] do
    for mask in [:2^d] do
      let l := tokensFor d mask
      if net l > 0 then
        IO.println (table l)
        IO.println (table l.reverse)
"""


def expected(d, mask, sign):
    centers = [8*i for i in range(d) if mask >> i & 1]
    partners = [8*i+1 for i in range(d) if not mask >> i & 1]
    if not partners:
        return [[i, -1, 0] for i in list(range(d))[::sign]]
    return [[x[0]//8, y[0]//8 if y else -1, rank]
            for x, y, rank, _ in slots(centers, partners, sign)]


if __name__ == '__main__':
    assert __debug__
    tests = marked = plain = longest = 0
    with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for d in range(14):
            for mask in range(2**d):
                if 2*mask.bit_count() <= d:
                    continue
                for sign in (1, -1):
                    line = lean.stdout.readline()
                    assert line.startswith('['), line
                    result = literal_eval(line)
                    assert result == expected(d, mask, sign), (d, mask, sign, result)
                    assert len(result) == mask.bit_count()
                    assert [r[0] for r in sorted(result)] == [
                        i for i in range(d) if mask >> i & 1]
                    assert sorted(r[1] for r in result if r[2]) == [
                        i for i in range(d) if not mask >> i & 1]
                    tests += 1
                    for _, partner, rank in result:
                        assert (partner < 0) == (rank == 0)
                        marked += rank > 0
                        plain += rank == 0
                        longest = max(longest, rank)
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{tests} oriented rows, {plain} plain and {marked} marked slots, '
          f'maximum rank {longest}. All comparisons passed.')
