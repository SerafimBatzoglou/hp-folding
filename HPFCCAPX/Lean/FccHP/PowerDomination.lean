module

public import FccHP.PowerContribution

/-! For a given sample each traversal contributes at most once, even when directed edges repeat. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

variable [DecidableEq A] (f : X → A) (u : X × I → Bool)

theorem mark_pos (e : X × I) : 0 ≤ mark u e := by unfold mark; split <;> norm_num

theorem score_nonneg (z : Sample X I t) : 0 ≤ score P R f u z := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split
  · exact (value P R f u z.1 a b).1
  exact le_rfl

theorem at_most_once (z : Sample X I t) (a : Fin t) :
    (∑ b : Fin t, if whenAt a b = z.2 then contribution P R f u z.1 a b else 0) ≤
    mark u (port P z.1 (stepAt a)) := by
  by_cases p : ∃ b, whenAt a b = z.2
  · obtain ⟨b,h⟩ := p
    have same (j : Fin t) : whenAt a j = z.2 ↔ b = j := by
      rw [← h,Fin.ext_iff]
      simp [whenAt,eq_comm,Fin.ext_iff]
    simp only [same,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact (value P R f u z.1 a b).2
  push Not at p
  simp only [ite_eq_right (p _),Finset.sum_const_zero]
  exact mark_pos _ _

theorem dominated (z : Sample X I t) :
    score P R f u z ≤ hits P (mark u) (2*t) z.1.1 z.1.2 := by
  rw [hits_sum P (mark u) z.1]
  apply Finset.sum_le_sum_of_injOn stepAt
  · exact (show Function.Injective (stepAt (t := t)) from
      fun _ _ h => Fin.ext (congrArg (@Fin.val (2*t)) h)).injOn
  · exact Finset.subset_univ _
  · exact fun a _ => at_most_once P R f u z a
  · exact fun _ _ _ => mark_pos _ _

end FccHP.Power
