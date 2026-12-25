module

public import CubicHP.SplitLoss
import Mathlib.Tactic.Ring.Basic

/-! The matching compiler needs bounded occurrence. Supply this
    from an ordinary three-literal formula using explicit edge lists. -/
@[expose] public section
namespace CubicHP.Clause

variable {J : ℕ} {W : Type} {l m e : Fin J → ℕ}
  (I : Threshold.Instance W) (F : ∀ i, Formula (l i) (m i))
  (recover : ∀ i, Assignment (m i) → W)

structure ThreeSource (q u v : ℕ) : Prop where
  pos : ∀ i, 0 < l i
  complete : ∀ i, (∃ x, I.test u v i.val x = true) →
    ∃ a, ∀ c, TrueAt (F i) a c
  witness : ∀ i, (∃ x, I.test u v i.val x = true) →
    ∀ a, q * (failures (F i) a).card < l i → I.test u v i.val (recover i a) = true

def unsplit (i : Fin J) (y : Assignment (l i * 3)) :=
  recover i (Edges.round (F i) y)

theorem scaled {r l n f b H q : ℕ} (pos : 0 < b) (size : n ≤ b*l)
    (loss : f ≤ (1+H)*r) (few : b*q*(1+H)*r < n) : q*f < l := by
  apply (Nat.mul_lt_mul_left pos).mp
  calc
    b * (q*f) ≤ b * (q*((1+H)*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ loss)
    _ = b*q*(1+H)*r := by ring
    _ < n := few
    _ ≤ b*l := size

variable (E : ∀ i, Edges (F i) (e i)) {D H q u v : ℕ}

theorem split_source (exp : ∀ i, (E i).Expands D H) (src : ThreeSource I F recover q u v) :
    FormulaSource I (fun i => (E i).splitFormula) (unsplit F recover)
      ((1+6*D)*q*(1+H)) (1+6*D) u v := by
  constructor
  · omega
  · intro i
    have := src.pos i
    omega
  · exact fun i => (exp i).bound
  · intro i yes
    obtain ⟨a,h⟩ := src.complete i yes
    exact ⟨_,(E i).complete h⟩
  · intro i yes a few
    exact src.witness i yes _
      (scaled (by omega : 0 < 1+6*D) (exp i).size ((exp i).loss a) few)

end CubicHP.Clause
