module

public import HP3D.ColumnFrequency

/-! Canonical marks for pairs and both orientations of triples. Only columns strictly inside a retained run may be marked as free. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

def stretch (d k n : ℕ) : List Bool :=
  List.replicate (min d n) false ++ List.replicate (n-(k+1)) true ++
    List.replicate (n-min d n-(n-(k+1))) false

def marks (d k : ℕ) (h : d ≤ k+1) : Mask k where
  signal := fun m => stretch d k (width m)
  len := by intro m; simp only [stretch,List.length_append,List.length_replicate]; omega
  on := by intro m; simp [stretch,List.countP_replicate]

theorem success (d k n i : ℕ) (e : d ≤ k+1) :
    (stretch d k n)[i]? = some true ↔ d ≤ i ∧ i+(k+1) < n+d := by
  simp only [stretch,List.getElem?_append,List.getElem?_replicate,
    List.length_append,List.length_replicate]
  split_ifs <;> simp <;> omega

def pairMask := marks 1 2 (by decide)
def leftMask := marks 2 3 (by decide)
def rightMask := marks 1 3 (by decide)

theorem pair_rule (m i : ℕ) :
    (pairMask.signal m)[i]? = some true ↔ 1 ≤ i ∧ i+2 < width m := by
  rw [pairMask,marks,success _ _ _ _ (by decide)]
  omega

theorem left_rule (m i : ℕ) :
    (leftMask.signal m)[i]? = some true ↔ 2 ≤ i ∧ i+2 < width m := by
  rw [leftMask,marks,success _ _ _ _ (by decide)]
  omega

theorem right_rule (m i : ℕ) :
    (rightMask.signal m)[i]? = some true ↔ 1 ≤ i ∧ i+3 < width m := by
  rw [rightMask,marks,success _ _ _ _ (by decide)]
  omega

theorem contains {k j : ℕ} (p : Mask k) (q : Mask j)
    (h : ∀ m i : ℕ, (p.signal m)[i]? = some true → (q.signal m)[i]? = some true)
    (l : List ℕ) (i : ℕ) :
    (l.flatMap p.signal)[i]? = some true → (l.flatMap q.signal)[i]? = some true := by
  induction l generalizing i with
  | nil => simp
  | cons m l ih =>
    simp only [List.flatMap_cons,List.getElem?_append,p.len,q.len]
    split
    · exact h _ _
    exact ih _

def tripleMask (left : Bool) := if left then leftMask else rightMask

theorem triple_pair (left : Bool) (a : Gaps) (i : ℕ) :
    ((tripleMask left).word a)[i]? = some true → (pairMask.word a)[i]? = some true := by
  apply contains
  intro m j
  cases left <;> simp only [tripleMask,Bool.false_eq_true,ite_false,ite_true,
    pair_rule,left_rule,right_rule] <;> omega

end Columns

end
end HP3D.Profile.Runs
