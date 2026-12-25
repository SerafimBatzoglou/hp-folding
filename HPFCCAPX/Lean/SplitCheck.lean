import FccHP.SplitPowers

/-! This finite test uses complete graphs up to size eight padded
to degree eight. It makes no claim about larger graphs. -/
open FccHP FccHP.Clause FccHP.Clause.Split

def exchange (m : ℕ) (x : Fin m × Fin 8) : Fin m × Fin 8 :=
  if h : x.1.val < 8 ∧ x.2.val < m then (⟨x.2,h.2⟩,⟨x.1,h.1⟩) else x

theorem twice (m : ℕ) (x : Fin m × Fin 8) : exchange m (exchange m x) = x := by
  unfold exchange
  split
  · simp [x.1.isLt,x.2.isLt]
  simp

def testPowers : Expander.Powers 2 8 :=
  fun _t => ⟨exchange _,exchange _,twice _,twice _⟩

def testLib : Library 16 := Expander.allSizes (by decide : 1 < 2) testPowers

def parse (xs : Array Nat) (l : ℕ) : Formula 4 l :=
  let code := fun x : Occ l => xs[3*x.1.val+x.2.val]?.getD 0
  ⟨fun x => Fin.ofNat 4 (code x / 2), fun x => code x % 2 == 1⟩

def digits (a : Assignment 4) : String :=
  String.join ((List.finRange 4).map (fun i => if a i then "1" else "0"))

def main : IO Unit := do
  let input ← IO.getStdin
  for s in (← input.readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let xs := ((s.splitOn " ").filterMap String.toNat?).toArray
    let l := xs.size / 3
    let F := parse xs l
    let W := wire testLib F
    let G := build F W
    for k in List.finRange (count 16 l) do
      let lit := fun d => 2*(G.name (k,d)).val + (G.sign (k,d)).toNat
      IO.println s!"{lit 0} {lit 1} {lit 2}"
    for mask in List.range (2^(l*3)) do
      let b : Assignment (l*3) := fun i => mask.testBit i.val
      let a := vote F (pull l b)
      IO.println s!"{digits a} {(failures F a).card}"
