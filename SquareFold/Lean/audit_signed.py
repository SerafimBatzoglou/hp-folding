"""Read the Lean signed table and physically recount the archived drawings.

The runs vary the even lengths, both marks independently on long gaps,
and the middle mark on short gaps. Run from SquareFold/Lean.
"""
from ast import literal_eval
from itertools import combinations, product
from pathlib import Path
from subprocess import PIPE, run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ledger import transitions, draw

SOURCE = """
import SquareFold.ReplayMoves
open SquareFold.Replay
#eval do
  let labels : List Gaps := [[4],[-2,2],[-4],[-2,-2],[2],[-2]]
  for f in [:4] do
    for a in labels do
      for b in labels do
        IO.println (horizontal a b f)
"""


def lengths(code):
    return [2] if code >= 4 else [4,6,8,12,40]


def marked(n,code):
    out = {0,n}
    if code in (1,3,5):
        out.add(1)
    if code in (2,3):
        out.add(n-1)
    return out


def adj(p,q):
    return abs(p[0]-q[0])+abs(p[1]-q[1]) == 1


def check(a,b,f,d,e,g,gain,kind):
    left,right,free,_ = draw(d,e,kind)
    assert free == g
    x = [(0,0)] + left
    y = [(1,0)] + right
    assert len(x) == d+1 and len(y) == e+1
    assert len(set(x+y)) == d+e+2
    assert adj(x[-1],y[-1])
    for path in (x,y):
        assert all(adj(i,j) for i,j in zip(path,path[1:]))
    for i,j in left+right:
        assert j > 0 or (j == 0 and (f & 1 and i < 0 or f & 2 and i > 1))
    c,h = x[-1]
    assert y[-1] == (c+1,h)
    for i,j in x+y:
        assert j <= h
        if j == h:
            assert not (g & 1 and i < c or g & 2 and i > c+1)
    u,v = marked(d,a),marked(e,b)
    same = sum(j-i > 1 and adj(path[i],path[j])
               for path,sel in ((x,u),(y,v)) for i,j in combinations(sorted(sel),2))
    across = sum(adj(x[i],y[j]) for i,j in product(u,v) if (i,j) not in ((0,0),(d,e)))
    assert gain <= same+across, (a,b,f,d,e,g,gain,kind)
    return gain == same+across


if __name__ == "__main__":
    assert __debug__
    result = run(["lake","env","lean","-DwarningAsError=true","--stdin"],
                 input=SOURCE,text=True,stdout=PIPE,check=True)
    lines = iter(result.stdout.splitlines())
    count = tests = tight = 0
    for f,a,b in product(range(4),range(6),range(6)):
        lean = literal_eval(next(lines))
        archive = transitions(a,b,f)
        assert sorted(lean) == sorted((g,2*(1+k)) for g,k,_ in archive), (a,b,f)
        count += len(lean)
        for d,e in product(lengths(a),lengths(b)):
            for edge in archive:
                tight += check(a,b,f,d,e,*edge)
                tests += 1
    assert next(lines,None) is None
    print(count,"options,",tests,"physical recounts,",tight,"tight.")
