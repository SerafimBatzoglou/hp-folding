"""Compare the disjoint extra products against the original price rules.

Try all small words, then force nonzero opening deductions by repeating
isolated doubles and long first entries across the two arms.
"""
from ast import literal_eval
from random import Random
from subprocess import check_output
from audit_units import expected
from bilateral import cuts
from inserts import rows
from matched_edges import label, bonus, terminal


def cases():
    for n in range(4096):
        yield ''.join('H' if n >> i & 1 else 'P' for i in range(12))
    rng = Random(17)
    for seed in ['PHHHHPPP', 'PHHPHPPP', 'PPHHHHPP', 'PHPPHHPP']:
        for _ in range(10):
            tiles = [seed] * 5 + ['PHPHPPPP', 'HPHPPPPP'] * 5
            rng.shuffle(tiles)
            word = ''.join(tiles)
            yield word
            yield word[::-1]


def trial(word, even):
    cells = {i for i, c in enumerate(word) if c == 'H'}
    bits = sum(1 << i for i in cells)
    X, Y, _ = rows(word, int(not even))
    tags = {g: label(g, cells, cells, d) for arm, d in ((X, 1), (Y, -1)) for g in arm}
    a, b, c, d = (sum(tags[g] in which for g in arm)
                  for arm in (X, Y) for which in ((4, 8), (1, 2)))
    total = l = r = 0
    n = len(word) + 4
    for matches in cuts(X, Y):
        for k, (x, y) in enumerate(matches):
            i, j = tags[x], tags[y]
            sep = (y[0] - x[0]) % n
            if sep <= 2 * (len(x) + len(y) - 2):
                total += terminal(i, j) - 2 * int(sep == 1)
            elif k == 0:
                total += 2 * int(n - sep >= 5 and x[0] - 1 in cells and y[0] + 1 in cells)
            else:
                total += bonus(i, j)
            if k and i in (4, 8) and j in (1, 2):
                l += 1
            if k and i in (1, 2) and j in (4, 8):
                r += 1
    charged = max(0, a*d - a - d) + max(0, b*c - b - c)
    credit = expected(bits, even, False, len(word))[12]
    assert credit + charged <= credit + l + r <= total
    return [a, b, c, d, l, r, charged, credit, total]


SOURCE = """
import SquareFold.FreeBill
open SquareFold.Units SquareFold.Units.Bonus SquareHP
def test (n length : ℕ) (even : Bool) : List ℤ :=
  let w := (List.range length).map fun i => if n.testBit i then Letter.H else Letter.P
  let s := X false (side w even)
  let t := Y false (side w (!even))
  [(longD s t).card, (freeD s t).card, (longD t s).card, (freeD t s).card,
    (plusLeft s t).card, (plusRight s t).card, supplement s t,
    (matrix s t).credit, ∑ p ∈ heads s ×ˢ reflect (-1) (heads t), actual s t p]
#eval show IO Unit from do
  for n in [:4096] do
    for even in [true,false] do
      IO.println (test n 12 even)
  for n in (FIXTURES : List ℕ) do
    for even in [true,false] do
      IO.println (test n 120 even)
"""


if __name__ == '__main__':
    assert __debug__
    words = list(cases())
    fixtures = [sum(1 << i for i, c in enumerate(w) if c == 'H') for w in words[4096:]]
    output = check_output(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                          text=True, input=SOURCE.replace('FIXTURES', str(fixtures)))
    answers = iter(output.splitlines())
    positive = both = added = 0
    for word in words:
        for even in (True, False):
            got = literal_eval(next(answers))
            wanted = trial(word, even)
            assert got == wanted, (word, even, got, wanted)
            positive += got[6] > 0
            both += min(got[4:6]) > 0
            added += got[6]
    assert not list(answers) and positive and both
    print(2 * len(words), "comparisons,", positive, "positive bounds,",
          both, "two-sided products,", added, "supplementary half contacts")
