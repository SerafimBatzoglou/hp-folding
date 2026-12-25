"""Test the stronger fixed-priority run bound on arbitrary flags.

Compare the Lean components against literal priority tests using the
charge convention in audit_switch_ends.run_pair_tests. Run here after
lake build. A True in a Lean run denotes a singleton.
"""
from ast import literal_eval
from subprocess import PIPE, Popen

SOURCE = """
import SquareFold.FlagSingles
open SquareFold.Alignment
def bits (i : ℕ) : List Bool :=
  (List.range i.log2).map fun j => i.testBit j
#eval show IO Unit from do
  for i in [2:64] do
    let a := bits i
    if ha : 0 < a.length then
     for j in [2:64] do
      let b := bits j
      if hb : 0 < b.length then
       for u in [true,false] do
        for f in [false,true] do
          for g in [false,true] do
            IO.println [losses u f a.length b 0,losses (!u) g b.length a 0,
              rebate u a b,recovery u f g a.length b.length,shared f g,
              retained ⟨a,f,ha⟩,retained ⟨b,g,hb⟩]
"""


def sizes(code):
    return [1 if code >> i & 1 else 2 for i in range(code.bit_length()-1)]


def rows():
    for i in range(2, 64):
        a = sizes(i)
        v = len(a)
        for j in range(2, 64):
            b = sizes(j)
            w = len(b)
            for priority in (0, 1):
                save = sum((x if s < t or s == t and not priority else y) == 1
                           for s, x in enumerate(a, 1) for t, y in enumerate(b, 1))
                first = v < w or v == w and not priority
                for f in (0, 1):
                    for g in (0, 1):
                        left = f*sum(y == 1 and (t < v or t == v and priority == 1)
                                     for t, y in enumerate(b))
                        right = g*sum(x == 1 and (s < w or s == w and priority == 0)
                                      for s, x in enumerate(a))
                        recovery = f*(1+g) if first else g*(1+f)
                        yield [left, right, save, recovery, f*g,
                               a[:v-f].count(1), b[:w-g].count(1)]


if __name__ == '__main__':
    assert __debug__
    total = tight = needed = strong = active = 0
    with Popen(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for ref in rows():
            raw = lean.stdout.readline()
            assert raw.startswith('['), raw
            actual = literal_eval(raw)
            assert actual == ref, (total, actual, ref)
            a, b, r, c, s, i, j = ref
            assert a+b+s+i*j <= r+c
            strong += a+b+s+i*j == r+c
            active += i*j > 0
            assert a+b+s <= r+c
            needed += a+b > r
            tight += a+b+s == r+c
            total += 1
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'{strong} tight after reserving singleton pairs, {active} nonzero reserves.')
    print(f'{total} fixed-priority tests, {tight} tight, {needed} requiring '
          'a run-end insertion. All comparisons passed.')
