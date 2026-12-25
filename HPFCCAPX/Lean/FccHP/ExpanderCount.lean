module

public import FccHP.ExpanderProjections

/-! If any k+1 projections fix only constants, the sum of projected
energies of a zero-mean function is at most k times its energy. -/
@[expose] public section
namespace FccHP.Expander
variable {X I : Type} [Fintype X]
namespace Projections
variable {P : Projections X I} {k : ℕ}

theorem count_aux [DecidableEq I] (rigid : P.Rigid k) (A U : Finset I)
    (d : Disjoint A U) (f : X → ℚ) (m : avg f = 0) (fix : P.Fixed U f) :
    (∑ i ∈ A, energy (P.op i f)) + U.card*energy f ≤ k*energy f := by
  induction A using Finset.induction_on generalizing U f with
  | empty =>
    rw [Finset.sum_empty,zero_add]
    by_cases h : k < U.card
    · rw [rigid U h f m fix]
      simp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) (nonneg f)
  | @insert a A ha ih =>
    obtain ⟨hu,dis⟩ := Finset.disjoint_insert_left.mp d
    have sep : Disjoint A (insert a U) := Finset.disjoint_insert_right.mpr ⟨ha,dis⟩
    have ext : P.Fixed (insert a U) (P.op a f) := by
      intro i h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact P.twice _ _
      exact P.fixed_op fix a i h
    have t := ih _ sep _ ((P.preserves a f).trans m) ext
    have zero : avg (P.residual a f) = 0 := by
      unfold residual
      rw [avg_sub,P.preserves,sub_self]
    have r := ih _ dis _ zero (P.fixed_residual fix a)
    rw [Finset.card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one] at t
    have eq : (∑ i ∈ A, energy (P.op i (P.op a f))) +
        (∑ i ∈ A, energy (P.op i (P.residual a f))) =
        ∑ i ∈ A, energy (P.op i f) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => P.split_along a i f)
    have e : energy (P.op a f) + energy (P.residual a f) = energy f := P.split _ _
    rw [Finset.sum_insert ha]
    linarith only [t,r,eq,congrArg (fun x : ℚ => (k:ℚ)*x) e,
      congrArg (fun x : ℚ => (U.card:ℚ)*x) e]

theorem count [Fintype I] (rigid : P.Rigid k) {f : X → ℚ} (m : avg f = 0) :
    ∑ i, energy (P.op i f) ≤ k*energy f := by
  classical
  simpa using count_aux rigid Finset.univ ∅ (by simp) f m (by simp [Fixed])

end Projections

end FccHP.Expander
