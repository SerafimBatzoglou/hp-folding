module

public import SquareHP.CleanBox
import Mathlib.Tactic.Linarith

/-! Discrete trim for the actual cell. Use constancy along the boundary
    to rule out even a narrow fjord through a deep face. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program.Cell
open Scan Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)
  {D : Box} {d : ℤ}

theorem trimmed (count : Budget C.value C.contour D d)
    {p : Site} (inner : D.Trim (2*d) p) :
    p ∉ C.rim ∧ Clear C.value p ∧ p ∈ C.region := by
  obtain ⟨A,h,stable,bot,full,good⟩ := count.pane_at inner
  obtain ⟨u,v,_,below,_,_,_,_,_,jumpAt,_⟩ := good
  change u < D.y0+d at below
  have adj : Adj (A.x1,u) (A.x1+1,u) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have cross : jump C.value (A.x1,u) (A.x1+1,u) ≠ 0 := by
    simpa [jump,left,south,sub_eq_zero] using
      (show C.value (A.x1,u) ≠ C.value (A.x1,u-1) from Ne.symm jumpAt)
  have far := (C.support _ _ adj cross).1
  have bare (q : Site) (mem : pane A q) : q ∉ C.rim := by
    intro a
    have z := (C.connected stable _ far).mpr ((C.connected stable q a).mp mem)
    have bad : A.y0 < u := z.2.2.1
    omega
  refine ⟨bare p h,C.support.clear (bare p h),?_⟩
  have openLine (k : ℤ) (a : p.1 ≤ k) (b : k ≤ A.x1) : Clear C.value (k,p.2) := by
    apply C.support.clear
    apply bare
    exact ⟨h.1.trans_le a,b,h.2.2⟩
  have eq := propagate (fun k => C.value (k,p.2)) h.2.1 (by
    intro t a b
    exact (openLine (t-1) (by omega) (by omega)).trans (openLine t a.le b)
      (by simp [Adj,dirs,Prod.mk_sub_mk]))
  show C.value p ≠ 0
  exact fun e => full (eq.symm.trans e)

namespace Room
variable {C} {m : ℕ} {z e : ℤ} (R : C.Room D m z e)
include R

theorem across : Across C.value C.contour D :=
  ⟨fun _ a => R.contains a,fun _ _ a n => C.edge_support a n⟩

theorem budget (pos : 0 < d) (wide : 4*d ≤ z)
    (small : e*(2*z+2*d+e)+2 < d^2) : Budget C.value C.contour D d := by
  have ge := R.dense.margin
  have k := R.dense.trim_scale pos (by nlinarith)
  refine ⟨R.across,pos,by omega,by omega,?_⟩
  have count : (C.contour.card : ℤ) - D.border ≤ 2*e := by
    have := C.edge_budget
    have := R.excess
    omega
  have miss : 4*((emptyFaces C.value D).card : ℤ) ≤ e*(4*z+e)+4 := R.vacant
  have h := mul_le_mul_of_nonneg_left count pos.le
  nlinarith only [small,miss,h,sq_nonneg e]

theorem trim (pos : 0 < d) (wide : 4*d ≤ z) (small : e*(2*z+2*d+e)+2 < d^2)
    {p : Site} (inner : D.Trim (2*d) p) :
    p ∉ C.rim ∧ Clear C.value p ∧ p ∈ C.region :=
  C.trimmed (R.budget pos wide small) inner

end Room
end SquareHP.Rails.Size.Program.Cell
