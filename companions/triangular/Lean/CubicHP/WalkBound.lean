module

public import CubicHP.WalkBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! The variable-length amplification inequality for any test that covers every agreeing split. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A B : Type} [DecidableEq B] [Inhabited A] [Fintype V] [Fintype A] [Fintype B]
  (G : Graph V A) (p : V → List A → B) (o : Order B) (m : V × A → ℚ)
  {d : ℕ} (r : Trial V A (steps d) → ℚ)

theorem weighted (size : Fintype.card B = 8)
    (nn : ∀ e, 0 ≤ m e) (rn : ∀ w, 0 ≤ r w)
    (covers : G.Covers p (G.label p o d) m r) :
    steps d * mean (density m) / 256 ≤ mean (fun w => r w * G.marks m w) := by
  have low := G.lower p m o d size nn
  have u := G.budget p (G.label p o d) m r nn rn covers
  have h := (mul_le_mul_of_nonneg_left low (sq_nonneg _)).trans u
  have pos : 0 < (steps d:ℚ) := by unfold steps; positivity
  apply le_of_mul_le_mul_left _ pos
  refine le_trans ?_ h
  have a : 0 ≤ mean (density m) :=
    div_nonneg (Finset.sum_nonneg (fun v _ =>
      div_nonneg (Finset.sum_nonneg (fun t _ => nn (v,t))) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  unfold steps
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg d) a]

variable [Nonempty V]

theorem bound (mix : G.Mixing) (size : Fintype.card B = 8)
    (bin : ∀ e, m e ^ 2 = m e) (sym : ∀ e, m (G.turn e) = m e)
    (indicator : ∀ w, r w ^ 2 = r w) (covers : G.Covers p (G.label p o d) m r) :
    (steps d*mean (density m)/256)^2 ≤
      mean r * (9*(steps d*mean (density m))+(steps d*mean (density m))^2) :=
  G.hit m mix bin sym r indicator (G.weighted p o m r size
    (fun e => (sq_nonneg _).trans_eq (bin e))
    (fun w => (sq_nonneg _).trans_eq (indicator w)) covers)

end Graph

end CubicHP.PortWalk
