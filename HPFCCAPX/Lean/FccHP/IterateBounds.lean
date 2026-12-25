module

public import FccHP.IterateStep

/-! The numberings have exactly the predicted sizes. Avoid evaluating large closed finite types. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

namespace Number

variable [Fintype V] [Fintype I] [Fintype A] [DecidableEq A]

theorem out_size (v : Number V) (i : Number I) (a : Number A) :
    (out v i a).size + (edges i a).size ≤ Table.Network.overhead a.size * (v.size+i.size) := by
  rw [← card (out v i a),← card (edges i a),← card a,← card v,← card i]
  exact Table.Network.linear

theorem lower_size (i : Number I) (a : Number A) : i.size ≤ (edges i a).size := by
  rw [← card (edges i a),Table.Network.constraints,card i]
  have p : 0 < Table.Network.multiplicity (Fintype.card A) := by
    unfold Table.Network.multiplicity; positivity
  exact (Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_right _ (by decide))

end Number

def overhead (t : ℕ) :=
  Table.Network.overhead (Number.tags.report Number.symbol t).size * (5+6*Compare.multiplicity t)

theorem tests_bounds (h : 0 < N) (le : N ≤ m) (pos : 0 < t) :
    N ≤ (Number.tests m N t).size ∧
    (Number.node m N).size + (Number.tests m N t).size ≤ (5+6*Compare.multiplicity t)*m := by
  rw [← Number.card (Number.tests m N t)]
  have v : (Number.node m N).size ≤ 5*m := by
    change Normalize.count m N + N ≤ _
    have := size_count h le
    omega
  obtain ⟨p,_,_,u⟩ := weights pos h le
  have g : 0 < Compare.multiplicity t := Nat.mul_pos (Nat.mul_pos
    (pow_pos (by decide) _) (by omega)) pos
  constructor
  · rw [total_size]
    exact (show N ≤ Normalize.count m N + marks m N by have := size_count h le; omega).trans
      (Nat.le_mul_of_pos_right _ g)
  · exact (Nat.add_le_add v u).trans_eq (by ring)

theorem size_step (B : System N) (h : 0 < N) (le : N ≤ B.tests) (pos : 0 < t) :
    N ≤ (B.step t).tests ∧ (B.step t).vars + (B.step t).tests ≤ overhead t * B.tests := by
  let a := Number.tags.report Number.symbol t
  let : Fintype (Report Tags Table.Symbol t) := Fintype.ofEquiv _ a.id.symm
  let : DecidableEq (Report Tags Table.Symbol t) := a.id.injective.decidableEq
  let v := Number.node B.tests N
  let i := Number.tests B.tests N t
  obtain ⟨k,g⟩ := tests_bounds h le pos
  exact ⟨k.trans (Number.lower_size i a),
    (Number.out_size v i a).trans
      ((Nat.mul_le_mul_left _ g).trans_eq (Nat.mul_assoc _ _ _).symm)⟩

end FccHP.Iterate
