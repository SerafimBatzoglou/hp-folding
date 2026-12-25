module

public import FccHP.Loss
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The two orientations of each marked edge pay for exactly six incidences. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} (f : Fold w) {x y : Site}

theorem covered_card (h : y ∈ f.opps x) :
    (f.covered x y).card = ((common x y).filter (f.Opp x)).card + 1 := by
  have e : f.covered x y = insert y ((common x y).filter (f.Opp x)) := by
    ext v
    simp only [covered, Finset.mem_filter, mem_opps, Finset.mem_insert,
      common, mem_star, Touch]
    constructor
    · rintro ⟨⟨a,b⟩,rfl|c⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨a,c⟩,b⟩
    · rintro (rfl|⟨⟨a,c⟩,b⟩)
      · exact ⟨f.mem_opps.mp h,Or.inl rfl⟩
      · exact ⟨⟨a,b⟩,Or.inr c⟩
  have out : y ∉ (common x y).filter (f.Opp x) := by
    intro a
    exact adj_irrefl y (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2
  rw [e, Finset.card_insert_of_notMem out]

theorem edge_six (h : y ∈ f.opps x) :
    (f.covered x y).card + (f.covered y x).card = 6 := by
  rw [f.covered_card h, f.covered_card (f.opps_symm h), common_comm y x]
  have p : (common x y).filter (f.Opp y) =
      (common x y).filter (fun z => ¬ f.Opp x z) := by
    ext t
    simp only [Finset.mem_filter, Opp]
    have a := (f.mem_opps.mp h).2
    unfold Opp at a
    by_cases b : x ∈ f.black <;> by_cases c : y ∈ f.black <;> simp_all
  rw [p]
  have q := Finset.card_filter_add_card_filter_not (s := common x y) (f.Opp x)
  rw [four_common (f.mem_opps.mp h).1] at q
  omega

theorem sum_credit : ∑ x ∈ f.support, f.credit x = 6 * marksCount w := by
  unfold credit
  rw [f.sum_mixed f.marks f.marks_subset (fun h => f.marks_symm h)
    (fun x y => (f.covered x y).card), ← f.marks_count, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ _ ∈ f.marks x, (6 : ℕ) :=
      Finset.sum_congr rfl (fun y hy => f.edge_six (f.marks_subset x hy))
    _ = _ := by simp [Nat.mul_comm]

def deficit := ∑ x ∈ f.support, f.loss x
def bad := f.support.filter fun x => 0 < f.loss x

theorem bad_bound : f.bad.card ≤ f.deficit := by
  have one : f.bad.card = ∑ _ ∈ f.bad, (1 : ℕ) := by simp
  rw [one, bad, Finset.sum_filter, deficit]
  apply Finset.sum_le_sum
  intro x _
  split <;> omega

theorem good_of_not_bad (h : x ∉ f.bad) : f.Good x := by
  by_cases a : x ∈ f.support
  · have n : ¬ 0 < f.loss x := fun b => h (Finset.mem_filter.mpr ⟨a,b⟩)
    exact Nat.eq_zero_of_not_pos n
  have e : f.opps x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun _ m => a (f.left_mem m))
  have d : f.marks x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun _ m => a (f.left_mem (f.marks_subset x m)))
  simp [Good,loss,e,extra,d]

theorem deficit_boundary :
    f.deficit + 6 * marksCount w = 2 * f.boundary + 3 * doubleCount w := by
  rw [deficit, ← f.sum_credit, ← f.sum_opps, ← f.sum_extra, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => f.loss_eq x)

end FccHP.Fold
