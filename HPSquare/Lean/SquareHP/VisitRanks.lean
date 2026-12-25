module

public import SquareHP.Reclock
public import SquareHP.VisitTiming

/-! H columns within the numbered section and an unchanged mounted
    piece have the appropriate transverse adjacencies at every rank. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i : ℕ}

theorem actual_ranks (i : ℕ) :
    P.topStart i = A.first i ∧ P.topEnd i = A.endAt i := by
  simp only [topStart,topEnd,topPlan,first,endAt]
  split <;> exact ⟨rfl,rfl⟩

include P in
theorem actual_window (i : ℕ) : A.first i < A.endAt i := by
  have w := P.top_ranks i
  rwa [(P.actual_ranks i).1,(P.actual_ranks i).2] at w

theorem unchanged (h : P.label i = i) : P.topPlan i = A.plan := by
  unfold topPlan
  rw [h,A.render_self,ite_self]

theorem mounted_ribbon (m : i ∈ A.objects) :
    Ribbon ((P.topPlan i).timer 10) (P.topTable i) (A.first i) (A.endAt i) (P.topSites i) := by
  rw [← (P.actual_ranks i).1,← (P.actual_ranks i).2]
  exact P.mounted m

theorem mounted_ends (i r : ℕ) :
    P.topTable i r (A.first i) = westPort (P.portE i) (P.level i) r ∧
    P.topTable i r (A.endAt i) = westPort (P.portW i) (P.level i) r := by
  rw [← (P.actual_ranks i).1,← (P.actual_ranks i).2]
  exact P.top_ports i r

theorem same_ranks (m : i ∈ A.objects) (h : P.label i = i) :
    Spelled (A.plan.timer 10) P.sacrificed (A.first i) (A.endAt i)
      (westPort (P.portE i) (P.level i)) (westPort (P.portW i) (P.level i)) (P.topSites i) := by
  have d := P.mounted_ribbon m
  rw [P.unchanged h] at d
  refine ⟨(P.actual_window i).le,_,d,fun r _ => P.mounted_ends i r,?_⟩
  intro k _ _ _ r _
  apply neighbor
  dsimp only [topTable,imageTable,Function.comp_apply,topMap,westbound,point]
  omega

theorem mark_ranks (m : i ∈ A.objects) :
    Spelled (A.plan.timer 10) P.sacrificed (A.markIn i) (A.lead i)
      (southPort (P.visitR i) (96*A.s.unitZ))
      (southPort (P.visitR i) (96*A.s.unitZ-A.markDrop)) (P.numbered i) := by
  refine ⟨(A.plan.marks_order 10 (A.start i)).le,P.numberPos i,
    A.south_marks i (P.visitR i) (96*A.s.unitZ),
    fun r _ => A.mark_ends (Strip.Inventory.small_mem m) _ _ r,?_⟩
  intro k _ _ _ r _
  apply neighbor
  dsimp only [numberPos,markTable,imageTable,Function.comp_apply,turnMark,southbound,point]
  omega

end SquareHP.Rails.Instance.Assignment
