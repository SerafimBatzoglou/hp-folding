module

public import HP3D.ColumnReturns

/-! Exactly which geometric route must pay the certified amount. Split the competing maxima without resolving ties. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


inductive Route where
  | contour | positive | negative | pair | front | nested | deep | down | center | up
  deriving DecidableEq, Repr

namespace Route

def allowed (k : ℕ) (plus : Bool) (i j : Side) : Route → Prop
  | .contour => True
  | .positive => 1 ≤ k ∧ plus = true ∧ 1 ≤ j.1
  | .negative => 1 ≤ k ∧ plus = false ∧ 1 ≤ i.1
  | .pair => 4 ≤ k ∧ 2 ≤ i.1
  | .front => 4 ≤ k ∧ 4 ≤ j.1
  | .nested => 7 ≤ k ∧ 8 ≤ i.1
  | .deep => 7 ≤ k ∧ 6 ≤ j.1
  | .down => 13 ≤ k ∧ 2 ≤ i.1
  | .center => 13 ≤ k ∧ 1 ≤ i.1 ∧ 3 ≤ j.1
  | .up => 13 ≤ k ∧ 4 ≤ j.1

def quote (k : ℕ) (hh : Bool) (i j : Side) : Route → ℕ
  | .contour => 0
  | .positive => if hh ∧ k < 4 then 2+j.2.toNat else min k 2
  | .negative => if hh then 3+i.2.toNat else min k 2
  | .pair => 4+i.2.toNat
  | .front => 6+j.2.toNat
  | .nested => 4+i.2.toNat+(k-5)/2
  | .deep => 6+j.2.toNat+(k-5)/2
  | .down | .center | .up => (k-3)/2

def Can (k : ℕ) (plus hh : Bool) (i j : Side) (n : ℕ) :=
  ∃ r, allowed k plus i j r ∧ quote k hh i j r = n

variable (k : ℕ) (plus hh : Bool) (i j : Side)

theorem none : Can k plus hh i j 0 := ⟨.contour,trivial,rfl⟩

theorem small : Can k plus hh i j (short k plus hh i j) := by
  by_cases h : k = 0
  · rw [short,ite_eq_left h]; exact none ..
  cases plus
  · by_cases a : i.1 = 0
    · simpa [short,h,a] using none k false hh i j
    refine ⟨.negative,⟨by omega,rfl,by omega⟩,?_⟩
    cases hh <;> simp [quote,short,h,a]
  by_cases a : j.1 = 0
  · simpa [short,h,a] using none k true hh i j
  refine ⟨.positive,⟨by omega,rfl,by omega⟩,?_⟩
  cases hh <;> simp [quote,short,h,a]
  split <;> omega

theorem backward (h : 4 ≤ k) : Can k plus hh i j (back k i) := by
  by_cases a : 2 ≤ i.1
  · by_cases d : 7 ≤ k ∧ 8 ≤ i.1
    · exact ⟨.nested,d,by simp [quote,back,a,d.2]⟩
    refine ⟨.pair,⟨h,a⟩,?_⟩
    simp only [quote,back,ite_eq_left a]
    split <;> omega
  simpa [back,a] using none k plus hh i j

theorem forward (h : 4 ≤ k) : Can k plus hh i j (Returns.front k j) := by
  by_cases a : 4 ≤ j.1
  · by_cases d : 7 ≤ k ∧ 6 ≤ j.1
    · exact ⟨.deep,d,by simp [quote,Returns.front,a,d.2]⟩
    refine ⟨.front,⟨h,a⟩,?_⟩
    simp only [quote,Returns.front,ite_eq_left a]
    split <;> omega
  simpa [Returns.front,a] using none k plus hh i j

theorem large : Can k plus hh i j (tube k i j) := by
  unfold tube
  split
  · rename_i h
    simp only [event,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨u,(v|v)|v⟩
    · exact ⟨.down,⟨u,v⟩,rfl⟩
    · exact ⟨.center,⟨u,v⟩,rfl⟩
    exact ⟨.up,⟨u,v⟩,rfl⟩
  exact none ..

theorem choose : Can k plus hh i j (pay k plus hh i j) := by
  have best {n m} (a : Can k plus hh i j n) (b : Can k plus hh i j m) :
      Can k plus hh i j (max n m) := by
    rcases le_total n m with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  unfold pay
  split
  · exact small ..
  exact best (best (small ..) (large ..))
    (best (backward k plus hh i j (by omega)) (forward k plus hh i j (by omega)))

end Route

end HP3D.Profile.Runs.Returns
