module

public import SquareHP.VisitRanks

/-! On a changed token put the original times directly onto the
    translated approach and body. Preserve both endpoints. Join the
    numbered ribbon on the source clocks in both cases. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i : ℕ} {L D : Regions} {n c : Costs}

theorem drawn_token (h : i ∈ A.stock.T) :
    Bundle (westPort (P.portE i) (P.level i)) (westPort (P.portW i) (P.level i))
      (A.elapsed i (P.label i)) (P.topSites i) := by
  have m := Finset.mem_union_left A.stock.C h
  apply (P.mounted_ribbon m).bundle (P.actual_window i).le _ (fun r _ => P.mounted_ends i r)
  intro r j
  rw [A.token_end h,topPlan,ite_eq_left h]
  exact (A.render i (P.label i)).token_tick j _

theorem changed_window (m : i ∈ A.objects) (bad : P.label i ≠ i) :
    i ∈ A.stock.T ∧ ∀ k, A.lead i < k → k < A.endAt i → k ∈ P.sacrificed := by
  have h : i ∈ A.stock.T := by
    by_contra no
    exact bad (P.cover_label (A.object_cover m no))
  refine ⟨h,?_⟩
  intro k a b
  rw [A.token_end h] at b
  apply Finset.mem_biUnion.mpr
  have u : i ∈ P.wrong := Finset.mem_filter.mpr ⟨h,bad⟩
  exact ⟨i,u,Finset.mem_Icc.mpr ⟨show A.first i ≤ k from a,show k ≤ A.last i from b.le⟩⟩

theorem VisitPaths.piece (w : P.VisitPaths i c n L D) (m : i ∈ A.objects) :
    Spelled (A.plan.timer 10) P.sacrificed (A.lead i) (A.endAt i)
      (southPort (P.visitR i) (96*A.s.unitZ-A.markDrop))
      (westPort (P.portW i) (P.level i)) (mergeSites D (P.topSites i)) := by
  by_cases eq : P.label i = i
  · have d := w.second
    rw [eq] at d
    have u : Spelled (A.plan.timer 10) P.sacrificed (A.lead i) (A.first i)
        (southPort (P.visitR i) (96*A.s.unitZ-A.markDrop))
        (westPort (P.portE i) (P.level i)) D :=
      d.spell _ (fun r _ => A.object_step m r) (south_rack _ _) (west_rack _ _)
    exact u.join (P.same_ranks m eq) (fun r _ => (A.plan.timer_mono 10 r).monotone) w.body
  obtain ⟨h,lost⟩ := P.changed_window m eq
  have d := w.second.join (P.drawn_token h) w.body
  have a : A.lead i < A.first i := Nat.lt_succ_self _
  apply d.reclock (a.trans (P.actual_window i)).le _ lost (south_rack _ _) (west_rack _ _)
  intro r j
  rw [A.token_end h]
  exact A.combined_time h (P.destination h) j

theorem VisitPaths.core (w : P.VisitPaths i c n L D) (m : i ∈ A.objects) :
    Spelled (A.plan.timer 10) P.sacrificed (A.markIn i) (A.endAt i)
      (southPort (P.visitR i) (96*A.s.unitZ))
      (westPort (P.portW i) (P.level i)) (P.coreSites i D) :=
  (P.mark_ranks m).join (VisitPaths.piece P w m)
    (fun r _ => (A.plan.timer_mono 10 r).monotone) w.numbers

end SquareHP.Rails.Instance.Assignment
