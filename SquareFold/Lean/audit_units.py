"""Independent comparison of the Lean counts with direct cluster grouping.

Inspect all masks of twelve potential sites, both assignments of parity
and both directions. Padding a shorter word by P's preserves these counts.
The Lean evaluation supplies data for comparison only.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_inner_counts import bound

SOURCE = """
import SquareFold.Isolation
open SquareFold.Units SquareHP
def word (n : ℕ) := (List.range 12).map (fun i => if n.testBit i then Letter.H else Letter.P)
def row (n : ℕ) (even rev : Bool) :=
  let s := side (word n) even
  let t := side (word n) (!even)
  let p := matrix (X rev s) (Y rev t)
  [p.f,p.c,p.i,p.A,p.g,p.d,p.j,p.B,p.z,p.h,p.n,p.m,p.credit,
    units s,units t,(edges s t).card,(isolated s t).card]
#eval show IO Unit from do
  for n in [:4096] do
    for even in [true,false] do
      for rev in [false,true] do
        IO.println (row n even rev)
"""


def groups(sites, sign):
    rows = []
    for i in sorted(sites, reverse=sign < 0):
        if rows and rows[-1][-1]+2*sign == i:
            rows[-1].append(i)
        else:
            rows.append([i])
    pairs = []
    for run in rows:
        if len(run)%2:
            pairs.append(run[:1])
            run = run[1:]
        pairs.extend(run[i:i+2] for i in range(0, len(run), 2))
    return pairs


def split(sites, other, sign):
    rows = groups(sites, sign)
    f = c = i = a = long_full = 0
    seconds, doubles = set(), set()
    for pair in rows:
        first = pair[0]
        lead = first-sign in other
        tail = len(pair) == 2 and pair[1]-sign in other
        short = first-2*sign in sites
        if len(pair) == 2:
            seconds.add(pair[1])
            doubles.add(first)
        if lead and tail:
            f += 1
            long_full += int(not short)
        elif lead and short:
            assert len(pair) == 2
            c += 1
        elif lead:
            a += 1
        elif tail:
            i += 1
    return (f,c,i,a), long_full, seconds, doubles, len(rows)


def expected(n, even, rev, length=12):
    x = {i for i in range(length) if (i%2 == 0) == even and n & (1<<i)}
    y = {i for i in range(length) if (i%2 == 0) != even and n & (1<<i)}
    sign = -1 if rev else 1
    X, a, left, firstX, u = split(x, y, sign)
    Y, b, right, firstY, v = split(y, x, -sign)
    pairs = [(i,j) for i in x for j in y if i-j == sign]
    z = sum(i in left and j in right for i,j in pairs)
    h = sum(i in left and j in firstY for i,j in pairs)
    assert h == sum(i in firstX and j in right for i,j in pairs)
    G = bound(len(pairs), X, Y, z, h, (a,b))
    assert G is not None
    total = sum(abs(i-j) == 1 for i in x for j in y)
    iso = sum(i-1 not in y and i+1 not in y for i in x)
    return [*X,*Y,z,h,a,b,G,u,v,total,iso]


if __name__ == '__main__':
    assert __debug__
    with Popen(['lake','env','lean','-DwarningAsError=true','--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for n in range(4096):
            for even in (True, False):
                for rev in (False, True):
                    raw = lean.stdout.readline()
                    assert raw.startswith('['), raw
                    actual = literal_eval(raw)
                    ref = expected(n, even, rev)
                    assert actual == ref, (n, even, rev, actual, ref)
        assert not lean.stdout.read() and lean.wait() == 0
    print('All 16384 directed count comparisons passed.')
