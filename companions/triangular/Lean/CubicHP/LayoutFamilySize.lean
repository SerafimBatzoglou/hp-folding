module

public import CubicHP.LayoutCounts
public import CubicHP.LayoutThreshold

/-! Closed row count and final output of every original threshold circuit. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Machine Sim BinarySource Ratios
variable {T : Task} (H : Hardware T)

def branchSize (t s w c : ℕ) :=
  windowSize H.first 0 t + 4 + digits w c (windowSize H.second w s)

def familySize (n t s w c : ℕ) :=
  let b := branchSize H t s w c
  b + (n+1)*(b+3)

theorem branch_count (src : List Bool) (t s w c : ℕ) (endBit : Bool → Bool)
    {n : ℕ} (j : Fin (n+1)) (m : ℕ) (ρ : Fin (bits n) → ℕ) :
    (branch H src t s w c endBit j m ρ).rows.length = branchSize H t s w c := by
  unfold branch branchSize
  rw [join_count,join_count,constant_count,
    compare_count _ _ _ _ _ _ (windowSize H.second w s)
      (fun _ _ => (shape _ _ _ _ _ _ _).1),
    (shape _ _ _ _ _ _ _).1]
  omega

theorem selector_count (src : List Bool) (n t s w c : ℕ) (endBit : Bool → Bool)
    (m : ℕ) (ρ : Fin (bits n) → ℕ) :
    (selector H src n t s w c endBit m ρ).rows.length = familySize H n t s w c := by
  rw [selector]
  rw [choose_count _ _ _ _ _ _ (branchSize H t s w c) (fun _ _ => rfl)
    (fun _ _ => branch_count _ _ _ _ _ _ _ _ _ _) (fun _ => branch_count _ _ _ _ _ _ _ _ _ _),
    List.length_finRange]
  rfl

variable (A : T.Approximation) (r : Factor) (i : T.Input) (j : Fin (Machine.levels A r))

def count :=
  let n := length A i
  familySize H n (H.testTime i n) (H.scoreTime i n) (H.width i n)
    (Stack.Scale.cutoff A r i j.val)

theorem family_count :
    (H.family A r i j).gates = count H A r i j ∧
    (program H i A r j).out = bits (length A i) + count H A r i j - 1 := by
  have eq : (program H i A r j).rows.length = count H A r i j :=
    selector_count _ _ _ _ _ _ _ _ _ _
  constructor
  · rw [← size,family,eq]
  · rw [← eq]
    unfold program selector
    dsimp only
    apply choose_out
    intro e
    have h := congrArg List.length e
    simp at h

end CubicHP.Wires.Layout
