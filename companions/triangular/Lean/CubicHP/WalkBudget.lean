module

public import CubicHP.WalkSplits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Charge each split to its own length and marked step, even for paths with loops. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A B : Type} [DecidableEq B] [Inhabited A]
  (G : Graph V A) (p : V → List A → B) (x : V → B) (m : V × A → ℚ)
  {d : ℕ} (r : Trial V A (steps d) → ℚ)

def Covers : Prop := ∀ (v : V) (l : Tape A (steps d)) (s : Split d),
  G.credit p x m v (List.ofFn l) s.1.val s.2.val ≤
    r (v,l,index s) * m (G.atStep v (List.ofFn l) s.1.val)

theorem pay (nn : ∀ e, 0 ≤ m e) (rn : ∀ w, 0 ≤ r w) (covers : G.Covers p x m r)
    (v : V) (l : Tape A (steps d)) :
    (∑ s : Split d, G.credit p x m v (List.ofFn l) s.1.val s.2.val) ≤
    ∑ k : Fin (steps d), r (v,l,k) * G.tally m (steps d) v l := by
  let cost := fun z : Fin (steps d) × Fin (steps d) =>
    r (v,l,z.1) * m (G.atStep v (List.ofFn l) z.2.val)
  have h : (∑ s : Split d, cost (slot d s)) ≤ ∑ z, cost z := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (rn _) (nn _))
  refine (Finset.sum_le_sum (fun s _ => covers v l s)).trans (h.trans_eq ?_)
  rw [Fintype.sum_prod_type,G.tally_sum]
  simp only [cost,Finset.mul_sum]

variable [Fintype V] [Fintype A]
theorem budget (nn : ∀ e, 0 ≤ m e) (rn : ∀ w, 0 ≤ r w) (covers : G.Covers p x m r) :
    ((d:ℚ)+1)^2 * mean (G.splitCost p x m d) ≤
      (steps d:ℚ) * mean (fun w => r w * G.marks m w) := by
  have eq : ((d:ℚ)+1)^2 = Fintype.card (Split d) := by simp [Split,sq]
  rw [eq,sum_mean]
  unfold splitCost
  rw [mean_sum (fun (s : Split d) v => mean fun l : Tape A (steps d) =>
    G.credit p x m v (List.ofFn l) s.1.val s.2.val),mean_pair]
  simp only [mean_pair,← avg_mul]
  refine mean_mono fun v => ?_
  rw [mean_sum (fun (s : Split d) (l : Tape A (steps d)) =>
    G.credit p x m v (List.ofFn l) s.1.val s.2.val)]
  refine mean_mono fun l => ?_
  have h := G.pay p x m r nn rn covers v l
  rw [avg_mul]
  rw [← sum_mean (fun k => r (v,l,k) * G.tally m (steps d) v l),Fintype.card_fin] at h
  exact h

end Graph

end CubicHP.PortWalk
