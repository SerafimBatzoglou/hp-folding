module

public import CubicHP.PredicateLoss

/-! Quantitative witness transfer through the Boolean test compiler.
    The denominator is multiplied by the exact per-test clause count. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

variable {J k : ℕ} {W : Type} {l m : Fin J → ℕ}
  (I : Threshold.Instance W) (T : ∀ i, Tests (l i) (m i) k)
  (recover : ∀ i, Assignment (m i) → W)

structure TestSource (q u v : ℕ) : Prop where
  pos : ∀ i, 0 < l i
  complete : ∀ i, (∃ x, I.test u v i.val x = true) →
    ∃ a, ∀ j, (T i).accepts j (read (T i) a j) = true
  witness : ∀ i, (∃ x, I.test u v i.val x = true) →
    ∀ a, q*(violations (T i) a).card < l i → I.test u v i.val (recover i a) = true

def formulas := fun i => formula (T i)
def decode (i : Fin J) (y : Assignment (vars (l i) (m i) k)) := recover i (project y)

theorem to_three {q u v : ℕ} (h : TestSource I T recover q u v) :
    ThreeSource I (formulas T) (decode (k := k) (l := l) recover) (factor k*q) u v := by
  constructor
  · exact fun i => Nat.mul_pos (h.pos i)
      (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega : 0 < 2+k))
  · intro i yes
    obtain ⟨a,ok⟩ := h.complete i yes
    exact ⟨_,complete (T i) a ok⟩
  · intro i yes a few
    apply h.witness i yes
    apply Nat.lt_of_mul_lt_mul_left (a := factor k)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q (loss (T i) a))).trans_lt ?_
    rw [← Nat.mul_assoc,Nat.mul_comm (factor k) (l i)]
    exact few

end CubicHP.Constraint
