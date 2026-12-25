module

public import SquareFold.Hits
public import SquareFold.Selection

/-! Unconditional approximation for minority count at most two.
No restriction on the word length, majority count or attachment of tails. -/
@[expose] public section
namespace SquareFold.Fan
open SquareHP

variable {w : Word}

/-- A positive score anywhere implies the search earns a contact. -/
theorem zero_case (f : Fold w) (h : (search w).score < 1) : f.score = 0 := by
  have aux (i : Idx w) (hi : i ∈ side w true) : (f.mates i).card = 0 := by
    by_contra ne
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    exact h.not_ge (one (mem_side.mp hi).1 hj)
  rw [← f.score_side true]
  exact Finset.sum_eq_zero aux

/-- If two contacts were missed, each minority index supplies at most one. -/
theorem one_case (f : Fold w) (h : (search w).score < 2) : f.score ≤ lo w := by
  have aux (i : Idx w) (hi : i ∈ side w (smallColor w)) : (f.mates i).card ≤ 1 := by
    by_contra bad
    exact h.not_ge (two (f := f) (mem_side.mp hi).1 (by omega))
  have s := Finset.sum_le_sum aux
  simpa only [f.score_side, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,small_card]
    using s

/-- Failure to score three removes the extra degree at the initial site.
Only the last index can still contribute an additional contact. -/
theorem two_case (f : Fold w) (h : (search w).score < 3) : f.score ≤ 2*lo w+1 := by
  have aux (i : Idx w) (hi : i ∈ side w (smallColor w)) :
      (f.mates i).card ≤ 2 + if i.val+1=w.length then 1 else 0 := by
    by_cases hz : i.val = 0
    · by_contra bad
      exact h.not_ge (three (f := f) (mem_side.mp hi).1 hz (by omega))
    simpa [free,hz] using degree f i
  have s := Finset.sum_le_sum aux
  rw [f.score_side,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      small_card,mul_comm,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      mul_one] at s
  have u : ((side w (smallColor w)).filter fun i => i.val+1=w.length).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm))
  omega

/-- Section 3.1, explicitly against every competitor. -/
theorem guarantee (w : Word) (small : lo w ≤ 2) (f : Fold w) :
    3*f.score ≤ 8*(search w).score := by
  have hi := capacity f
  unfold cap at hi
  have ub : f.score ≤ 6 := by split at hi <;> omega
  by_cases low : (search w).score < 1
  · have := zero_case f low
    omega
  by_cases mid : (search w).score < 2
  · have := one_case f mid
    omega
  by_cases endpt : (search w).score < 3
  · have := two_case f endpt
    omega
  omega

theorem guarantee_optimum (w : Word) (small : lo w ≤ 2) :
    3*optimum w ≤ 8*(search w).score :=
  guarantee w small (best_exists w).choose

end SquareFold.Fan
