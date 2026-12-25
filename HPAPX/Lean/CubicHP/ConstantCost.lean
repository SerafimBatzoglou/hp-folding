module

public import CubicHP.Mass

/-! Data weight depends on the parameter sizes only. This lets the
    cross count apply to all inputs, including graphs with no triangles. -/
@[expose] public section
namespace CubicHP.Build
open Spell

theorem add_cost (l r : List ℕ) : cost (l ++ r) = cost l + cost r := by
  simp only [cost,List.map_append,List.sum_append]

theorem flat_cost {α : Type} (l : List α) (f k : α → List Gate)
    (eq : ∀ i, cost ((f i).map fire) = cost ((k i).map fire)) :
    cost ((l.flatMap f).map fire) = cost ((l.flatMap k).map fire) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,add_cost,add_cost,
      eq,ih]

def bitCost (s : Side) (x y : Bool) :=
  cost ((List.ofFn fun j : Fin 6 => Gate.mk 2 (dataHit ⟨s,x,y⟩ j)).map fire)

theorem bit_cost (s : Side) (x y : Bool) : bitCost s x y = 50 := by
  cases s <;> cases x <;> cases y <;> decide

variable {M w : ℕ}

theorem data_cost (s t : Side) (A B C D : Name M w) :
    weight (data s A B) = weight (data t C D) := by
  unfold weight data schedule
  apply congrArg (· + 3)
  apply flat_cost
  intro i
  simp only [packet,List.map_append,add_cost]
  apply congrArg (cost (preamble.map fire) + ·)
  apply flat_cost
  intro j
  exact (bit_cost s (A i j) (B i j)).trans (bit_cost t (C i j) (D i j)).symm

def zero (M w : ℕ) : Name M w := fun _ _ => false

theorem supply_cost (pos : 0 < w) (A C : Name M w) :
    weight (supply A C) = weight (supply (zero M w) (zero M w)) := by
  let Z := zero M w
  have u := cross_mass A Z C pos
  have v := cross_mass Z Z Z pos
  rw [data_cost .AB .AB A Z Z Z,data_cost .BC .BC Z C Z Z] at u
  exact Nat.add_left_cancel (u.trans v.symm)

end CubicHP.Build
