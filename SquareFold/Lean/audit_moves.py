"""Check Lean's unsigned option tables against the archived S83 generator.

Run from SquareFold/Lean. For each nominal input also test independently
stretched advances against the original move generator.
"""
from ast import literal_eval
from itertools import product
from pathlib import Path
from subprocess import PIPE, run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bilateral import mask
from hook_pairs import options

SOURCE = """
import SquareFold.ReplayMoves
open SquareFold.Replay
#eval do
  for f in [0,1,2,3,6,7] do
    for d in [2:10] do
      for e in [2:10] do
        if d%2 == e%2 then
          for r in [0,2,4,6,8] do
            let choices := if d%2 == 0 then even f d e r else odd f d e r
            IO.println ([f,d,e,r],choices)
"""


def reference(f,d,e,r):
    old = f - 2 if f >= 6 else f
    source = mask(old, -1 if d % 2 else 1)
    if source == 5:
        return []
    # Left slides are obtained by exchanging arms in the caller.
    return [(6 if g == 4 else g, 2*gain)
            for g,kind,gain in options(source,d,e,r,side=True)
            if kind != "left"]


def stretch(d):
    return [d] if d <= 2 else [d,d+2,d+20]


def dominates(actual, wanted):
    f,v = actual
    g,w = wanted
    return v >= w and (f == g or (f < 4 and f & g == g))


if __name__ == "__main__":
    assert __debug__
    result = run(["lake","env","lean","-DwarningAsError=true","--stdin"],
                 input=SOURCE,text=True,stdout=PIPE,check=True)
    seen = set()
    checks = count = 0
    for line in result.stdout.splitlines():
        (f,d,e,r), offered = literal_eval(line)
        assert (f,d,e,r) not in seen
        seen.add((f,d,e,r))
        ref = reference(f,d,e,r)
        assert sorted(offered) == sorted(ref), (f,d,e,r,offered,ref)
        count += len(offered)
        for x,y,z in product(stretch(d),stretch(e),stretch(r)):
            variants = reference(f,x,y,z)
            for target in offered:
                assert any(dominates(q,target) for q in variants), (f,x,y,z,target)
                checks += 1
    assert len(seen) == 960
    print(len(seen),"inputs,",count,"options,",checks,"length checks including stretches.")
