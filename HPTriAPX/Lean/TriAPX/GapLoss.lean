module
public import TriAPX.GapArithmetic

/-! The NO direction of the value gap for a word with the prescribed
inventory and layout. No assumption is made about any fold or its score. -/
@[expose] public section
namespace TriAPX.Triples
variable {α : Type} [Fintype α] {v n p d g b : ℕ} {B : Triples α}

structure Inventory (B : Triples α) (n b : ℕ) where
  N : ℕ
  q : ℕ
  ne : 1 ≤ n
  columns : N ≤ 147*n
  rows : q ≤ 47*n+1
  size : Fintype.card α = tripleCount n N q
  tags : ∀ a, B.tag a ≤ b

namespace Inventory
variable (I : B.Inventory n b)
include I

theorem even : Even (Fintype.card α) := I.size.symm ▸ tripleCount_even n I.N I.q

theorem linear : ceiling B.word ≤ upperRate b*n :=
  B.upper I.size I.tags I.ne I.columns I.rows

theorem nonzero : 0 < ceiling B.word := by
  have count := I.size
  have := I.ne
  unfold tripleCount at count
  have h : Fintype.card α ≤ (hs B.word).card := by
    rw [B.h_count]
    calc
      _ = ∑ _ : α, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega
  have := B.starts_count
  unfold ceiling
  omega

variable {P : Plan B.word} {F : Formula v n} {X : Variables B.word v}

theorem sound (A : P.Layout X F p d) (f : Fold B.word) :
    (failures F (P.decode X f)).card*p ≤
      (82*(ceiling B.word-f.score)*p + 968*n)*d := by
  have t := Plan.sound A f
  rw [B.loss I.even,← Nat.mul_assoc 41 2] at t
  exact t

theorem below (A : P.Layout X F p d) (fraction : 1 ≤ g) (period : 1936*d*g ≤ p)
    (far : F.Far g) : Below B.word (gapFactor d g b) := by
  have large := gapFactor_large (b := b) A.positive fraction
  have pos : 0 < p := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) A.positive) fraction) period
  obtain ⟨f,eq⟩ := optimum_attained B.word
  have t := gap_arithmetic pos period (far (P.decode X f)) (I.sound A f)
  rw [eq] at t
  apply below_of_loss B.spelling.isolated large I.nonzero
  apply I.linear.trans
  apply (Nat.mul_le_mul_left (upperRate b) t).trans
  unfold gapFactor
  exact le_of_eq (by ring)

end Inventory
end TriAPX.Triples
