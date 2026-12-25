import CubicHP.RowProof

/-! Print the catalogue, including the two price exceptions of the graph.
Run this with the project environment, without modifying the proof. -/
open CubicHP.Ratio CubicHP.Ratio.Frontier.Interval
open CubicHP.Ratio.Frontier.Interval.Opt CubicHP.Ratio.Frontier.Interval.Edit

def ints (xs : List Nat) := String.intercalate " " (xs.map toString)
def main : IO Unit := do
  let codes := [0,1,2,3,4,5,6,7,8,10,13,15,17,18]
  for l in [false,true] do
    for h in [false,true] do
      for (k,p) in book l h do
        let ms := masks k
        IO.println ("G " ++ ints ([l.toNat,h.toNat,k,p,(regular ms).toNat] ++ ms))
      for t in catalogue l h do
        let tests := t.tests.map fun test => (codes.filter test).map (fun i => 2^i) |>.sum
        IO.println ("T " ++ ints ([l.toNat,h.toNat,t.tag,t.wait.toNat] ++ tests))
        let r := recipe t.tag
        let name := ((reprStr r.route).splitOn ".").getLast!
        let fields := [t.tag,t.fee,r.anchor,r.bonus,r.direct.toNat,r.padLong.toNat,
          t.tests.length,t.wait.toNat] ++ r.deleted
        IO.println ("R " ++ name ++ " " ++ ints ([l.toNat,h.toNat] ++ fields))
