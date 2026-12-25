module

public import FccHP.NormalizeColors

/-! A disagreeing port crosses exactly two color cuts. Recoloring to plurality costs at most twice the disagreements. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable [DecidableEq A] [Fintype X] (M : Menu A) (u : X → A)

variable [Fintype A] [Fintype I] (P : Equiv.Perm (X × I))

omit [Fintype I] [Fintype X] in
theorem two_colors (x y : A) :
    (∑ a, if decide (x = a) ≠ decide (y = a) then 1 else (0:ℕ)) =
    2 * (if x ≠ y then 1 else 0) := by
  by_cases h : x = y
  · simp [h]
  have p (a) : (if decide (x = a) ≠ decide (y = a) then 1 else (0:ℕ)) =
      (if x = a then 1 else 0) + (if y = a then 1 else 0) := by
    by_cases r : x = a
    · subst a
      simp [Ne.symm h]
    by_cases s : y = a <;> simp [r,s]
  simp only [p,Finset.sum_add_distrib]
  simp [h]

theorem double_count :
    (∑ a, (boundary P (indicator u a)).card) = 2 * (broken u P).card := by
  unfold boundary broken
  simp only [Finset.card_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => two_colors _ _

omit [Fintype I] in
theorem edit_count :
    (changed M u).card = ∑ a, if a = winner M u then 0 else (group u a).card := by
  let k := winner M u
  have p (a) : (if a = k then 0 else (group u a).card) =
      ∑ x, if u x = a then (if a = k then 0 else 1) else 0 := by
    by_cases h : a = k <;> simp [h,group]
  change _ = ∑ a, if a = k then 0 else (group u a).card
  simp only [p]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [changed,Finset.card_filter]
  simp only [k,ite_not]

theorem uniform (expand : Cuts P) :
    (changed M u).card ≤ 2 * (broken u P).card := by
  rw [edit_count,← double_count]
  apply Finset.sum_le_sum
  intro a _
  split
  · exact Nat.zero_le _
  rename_i h
  exact (small_side M u a h).trans (expand _)

end FccHP.Normalize
