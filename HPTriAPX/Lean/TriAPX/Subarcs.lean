module
public import TriAPX.StepLoss

/-! Express both versions of (3.1) as sums over pairs of vertex
indices. Intervals may share vertices but may not share steps. -/
@[expose] public section
namespace TriAPX
open Finset

abbrev Subarcs := Ray → Finset (ℕ × ℕ)

def stepsOf (p : ℕ × ℕ) := Ico p.1 p.2

structure Admissible (F : Subarcs) : Prop where
  ordered : ∀ i, ∀ p ∈ F i, p.1 ≤ p.2
  separate : ∀ i, (↑(F i) : Set (ℕ × ℕ)).PairwiseDisjoint stepsOf

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

def displacement (i : Ray) (p : ℕ × ℕ) := W.sample i p.2 - W.sample i p.1

def projectedLoss (F : Subarcs) : ℤ :=
  ∑ i, ∑ p ∈ F i, (2*((p.2 : ℤ)-p.1) - proj (normal (W.alongDir i)) (W.displacement i p))

def distanceLoss (F : Subarcs) : ℤ :=
  ∑ i, ∑ p ∈ F i, ((p.2 : ℤ)-p.1 - gauge (W.displacement i p))

theorem dominates (F : Subarcs) : 2*W.distanceLoss F ≤ W.projectedLoss F := by
  rw [distanceLoss,projectedLoss,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have := (normal_bound (W.alongDir i) (W.displacement i p)).2
  omega

theorem sum_steps {F : Subarcs} (h : Admissible F) :
    W.projectedLoss F = ∑ i, W.loss i ((F i).biUnion stepsOf) := by
  apply sum_congr rfl
  intro i _
  rw [loss,sum_biUnion (h.separate i)]
  apply sum_congr rfl
  intro p hp
  exact (W.interval_loss i (h.ordered i p hp)).symm

/-- The complete projection account for any twelve ordered brackets
on the actual circuit. The endpoint error is their total support drop. -/
theorem subarcs (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (a b : Ray → ℕ) (ab : ∀ i, a i ≤ b i) (bt : ∀ i, b i ≤ W.duration i)
    {F : Subarcs} (h : Admissible F)
    (between : ∀ i, ∀ p ∈ F i, a i ≤ p.1 ∧ p.2 ≤ b i) :
    2*W.distanceLoss F ≤ W.projectedLoss F ∧
    W.projectedLoss F ≤ 2*((C.len : ℤ)-C.box.total) +
      ∑ i, (W.depth i (W.sample i (a i)) + W.depth i (W.sample i (b i))) := by
  refine ⟨W.dominates F,?_⟩
  rw [W.sum_steps h]
  apply W.bracketed s per a b ab bt
  intro i
  apply biUnion_subset.mpr
  intro p hp
  exact Ico_subset_Ico (between i p hp).1 (between i p hp).2

end Stops
end TriAPX
