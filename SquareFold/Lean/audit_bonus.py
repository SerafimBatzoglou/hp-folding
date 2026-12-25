"""Adversarial check of every marked credit on twelve-site words.

Rotate the physical representatives and apply the published bonus and
terminal tables. Compare with Lean's lower credits pair by pair, also
checking the total against the numerical lower bound. Both readings
are included since the word family is closed under reversal.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bilateral import cuts
from inserts import rows
from matched_edges import label, bonus, terminal
from audit_units import expected

SOURCE = """
import SquareFold.MarkedBonus
open SquareFold.Units SquareHP
def word (n : ℕ) := (List.range 12).map (fun i => if n.testBit i then Letter.H else Letter.P)
def row (n : ℕ) (even : Bool) : List (List ℤ) :=
  let s := X false (side (word n) even)
  let t := Y false (side (word n) (!even))
  let A := heads s
  let B := reflect (-1) (heads t)
  let f := Bonus.firstCredit s t (Bonus.openings s t)
  let g := Bonus.secondCredit s t
  let h := Bonus.deep s t
  let k := Bonus.shallow s t
  (A.sort (· ≤ ·)).flatMap fun x => (B.sort (· ≤ ·)).map fun y =>
    let p := (x,y)
    [x,y,Bonus.token f p,Bonus.token g p,Bonus.token h p,Bonus.token k p,Bonus.award s t p]
#eval show IO Unit from do
  for n in [:4096] do
    for even in [true,false] do
      IO.println (row n even)
"""


def check(word, even, data, lower):
    X, Y, _ = rows(word, int(not even))
    n = len(word) + 4
    sites = {i for i, bit in enumerate(word) if bit == 'H'}
    values = {(x,y): (a,b,h,k,v) for x,y,a,b,h,k,v in data}
    assert len(values) == len(data) == len(X)*len(Y)
    total = deep = shallow = opened = 0
    for run in cuts(X,Y):
        for i,(g,t) in enumerate(run):
            x,y = g[0],t[0]
            a,b,h,k,v = values.pop((x,y))
            assert v == a+b+2*h+k
            left = label(g, sites, sites, 1)
            right = label(t, sites, sites, -1)
            inside, outside = (y-x)%n, (x-y)%n
            if inside <= 2*(len(g)+len(t)-2):
                assert i+1 == len(run)
                upper = terminal(left,right)-2*int(inside == 1)
                deep += int(inside == 3)
                shallow += int(inside == 1)
            elif i == 0:
                upper = 2*int(outside >= 5 and x-1 in sites and y+1 in sites)
                opened += int(v > 0)
            else:
                upper = bonus(left,right)
            assert 0 <= v <= upper, (word,even,run,x,y,left,right,v,upper,a,b,h,k)
            total += v
    assert not values
    assert total >= lower, (word,even,total,lower)
    return len(data),deep,shallow,opened


if __name__ == '__main__':
    assert __debug__
    counts = [0]*4
    with Popen(['lake','env','lean','-DwarningAsError=true','--stdin'],
               text=True, stdin=PIPE, stdout=PIPE) as lean:
        lean.stdin.write(SOURCE)
        lean.stdin.close()
        for n in range(4096):
            w = ''.join('H' if (n>>i)&1 else 'P' for i in range(12))
            for even in (True, False):
                raw = lean.stdout.readline()
                assert raw.startswith('['), raw
                out = check(w, even, literal_eval(raw), expected(n,even,False)[12])
                counts = [x+y for x,y in zip(counts,out,strict=True)]
        assert not lean.stdout.read() and lean.wait() == 0
    print(f'8192 readings, {counts[0]} pairs. Inward distances three and one '
          f'{counts[1]}, {counts[2]}. Ordinary openings with credit {counts[3]}. All passed.')
