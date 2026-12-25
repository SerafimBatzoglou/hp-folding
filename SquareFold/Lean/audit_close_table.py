"""Compare the Lean DP with a direct enumeration of directed layouts.

Run from SquareFold/Lean after lake build. No code from the proof is
used to compute the reference lengths. In the reference the first
head is restricted to one period. Later steps are checked on absolute
head coordinates, with no merging of continuations.
"""
import random
import subprocess
from functools import lru_cache

PROBE = """import SquareFold.CloseTable
open SquareFold SquareHP
def layerTest (n mask : ℕ) : ℕ :=
  let w : Word := List.replicate n Letter.H
  let sites := (Finset.univ : Finset (Idx w)).filter (fun j => mask.testBit j.val)
  let b := Sites.board false sites
  ((List.range 5).filter fun r => (Swing.Near.solve b r).isSome).length
"""


def enumerate_layouts(n, mask):
    period = n+4+n%2
    def hit(x):
        return (mask >> (x % period)) & 1

    possible = []
    for a in range(2*period):
        for c in range(a+2, min(a+period-3, 2*period), 2):
            if hit(a) and hit(c-1) and hit(c+1):
                possible.append((a, c, a, -1-c, 0, 2))
            if hit(a-1) and hit(a+1) and hit(c):
                possible.append((a, c, a-1, -c, 2, 0))

    @lru_cache(None)
    def longest(old):
        a, c, left, right, l, r = old
        answer = 1
        for new in possible:
            x, y, L, R, u, v = new
            if not (a < x < y < c):
                continue
            d, e = L-left-l, R-right-r
            if u:
                d, e = e, d
            if l == u:
                if d < 4 or e < 2 or d%2 or e%2:
                    continue
            elif d < 1 or e < 3 or not d%2 or not e%2:
                continue
            assert c-a-1 == d+e+y-x+1
            answer = max(answer, 1+longest(new))
        return answer
    return min(4, max((longest(m) for m in possible if m[0] < period), default=0))


if __name__ == "__main__":
    assert __debug__
    rng = random.Random(3841)
    boards = [(n, (1 << n)-1) for n in (0, 3, 7, 10, 16)]
    boards += [(n, rng.getrandbits(n)) for n in (5, 8, 11, 14, 17)]
    src = PROBE+"\n#eval ["+",".join(f"layerTest {n} {m}" for n, m in boards)+"]\n"
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=src,
                          text=True, stdout=subprocess.PIPE, check=True)
    expected = [enumerate_layouts(n, mask)+1 for n, mask in boards]
    assert proc.stdout.strip() == str(expected), (expected, proc.stdout)
    print(len(boards)*5, "layer decisions verified", expected)
