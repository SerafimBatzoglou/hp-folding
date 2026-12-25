module

public import SquareHP.TopRow

/-! The frame train on its original clocks. Access is restricted to
    the two axial rays even where a square overhangs its terminal. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {r s : ℕ} {p : Site}

def trainW := 844*A.s.unitZ
def trainE := A.frameOrigin + A.plan.axisX 10 A.trainEnd

theorem train_ranks : A.trainStart < A.trainEnd := by
  have w := A.plan.span_width 0 (10*A.s.m-1)
  rw [Nat.zero_add] at w
  unfold trainStart trainEnd
  omega

theorem train_ports (r : ℕ) :
    A.trainTable r A.trainStart = eastPort A.trainW A.s.frameY r ∧
    A.trainTable r A.trainEnd = eastPort A.trainE A.s.frameY r := by
  simp only [trainTable,frameMap,eastbound,imageTable,Function.comp_apply,point,eastPort,
    trainW,trainE,trainStart,frameOrigin,Size.Plan.centerX,Size.Plan.axisX,Prod.mk.injEq]
  exact ⟨⟨by omega,by omega⟩,trivial,by omega⟩

theorem train_extent :
    A.trainW < A.trainE ∧ A.trainE < A.gateR ∧ A.trainE%2 = 0 := by
  have a := A.plan.timer_mono 10 2 A.train_ranks
  have b := A.axis_stop
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have u := A.plan.axis_even 10 A.trainStart
  have v := A.plan.axis_even 10 A.trainEnd
  change A.plan.axisX 10 A.trainStart < A.plan.axisX 10 A.trainEnd at a
  have h : A.frameOrigin = A.trainW-A.plan.axisX 10 A.trainStart := rfl
  unfold trainE gateR
  have t : A.trainW%2 = 0 := by unfold trainW; omega
  omega

theorem train_spelled (E : Finset ℕ) :
    Spelled (A.plan.timer 10) E A.trainStart A.trainEnd
      (eastPort A.trainW A.s.frameY) (eastPort A.trainE A.s.frameY) A.trainSites := by
  refine ⟨A.train_ranks.le,_,A.train,fun r _ => A.train_ports r,?_⟩
  intro k _ _ _ r _
  apply neighbor
  dsimp only [trainTable,imageTable,Function.comp_apply,frameMap,eastbound,point]
  omega

theorem train_axial (hr : r ≤ 4) (hs : s ≤ 4) (a : A.trainSites s p) (e : Bool)
    (x : if e then A.trainE ≤ p.1 else p.1 ≤ A.trainW)
    (y : p.2 = A.s.frameY+((r:ℤ)-2)) :
    r = s ∧ p = A.trainTable r (Size.Plan.portAt A.trainStart A.trainEnd e) := by
  obtain ⟨q,b,rfl⟩ := a
  have u : A.plan.axial 10 A.trainStart A.trainEnd e r q := by
    have h : A.frameOrigin = A.trainW-A.plan.axisX 10 A.trainStart := rfl
    simp only [frameMap,eastbound,trainE] at x y
    unfold Size.Plan.axial
    cases e <;> simp only [Bool.false_eq_true,↓reduceIte] at x ⊢ <;> omega
  obtain ⟨w,g⟩ := A.plan.only_port A.scaled Size.Plan.mobileBlock
    A.frame_train A.train_ranks.le hr hs e u b
  exact ⟨w,congrArg A.frameMap g⟩

end SquareHP.Rails.Instance
