module

public import SquareHP.Realization

/-! The two geometric directions of APX Section 1 for a common literal
    HP word. Only the input triple list is quantified. No timing claim. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

theorem best_matching :
    ∃ M, A.Feasible M ∧ ∀ N, A.Feasible N → N.card ≤ M.card := by
  classical
  let I := (Finset.range (A.s.q+1)).filter (fun n => ∃ M, A.Feasible M ∧ M.card = n)
  have mem (M) (h : A.Feasible M) : M.card ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (A.feasible_bound h)),M,h,rfl⟩
  obtain ⟨k,e,m⟩ := I.exists_max_image id ⟨_,mem _ A.empty_feasible⟩
  obtain ⟨M,h,rfl⟩ := (Finset.mem_filter.mp e).2
  exact ⟨M,h,fun N v => m _ (mem N v)⟩

noncomputable def matchingOpt := A.best_matching.choose.card

theorem geometry :
    A.s.ceiling ≤ 20000000000*A.s.m ∧
    (∀ f : Fold A.word, f.score ≤ A.s.ceiling ∧ A.Feasible (A.decode f) ∧
      A.s.q ≤ (A.decode f).card + 16000*(A.s.ceiling-f.score) + 8003138) ∧
    (∀ M, A.Feasible M → ∃ g : Fold A.word,
      A.s.ceiling ≤ g.score+5256*(A.s.q-M.card)) ∧
    A.s.ceiling ≤ optimum A.word + 5256*(A.s.q-A.matchingOpt) :=
  ⟨A.s.linear,fun f => ⟨A.upper f,A.quality f⟩,fun _ => completeness,
    optimum_lower A.best_matching.choose_spec.1⟩

theorem manuscript_bounds :
    A.s.ceiling ≤ 20000000000*A.s.m ∧
    (∀ f : Fold A.word, f.score ≤ A.s.ceiling ∧ A.Feasible (A.decode f) ∧
      A.s.q ≤ (A.decode f).card + 40000*(A.s.ceiling-f.score) + 200000000) ∧
    A.s.ceiling - 5400*(A.s.q-A.matchingOpt) ≤ optimum A.word := by
  have := A.geometry.2.2.2
  exact ⟨A.soundness.1,A.soundness.2,by omega⟩

end SquareHP.Rails.Instance
