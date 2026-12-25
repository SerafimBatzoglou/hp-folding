module
public import TriAPX.ArcFlow

/-! Propagate the exterior along the two unused tails of a contact cycle.
No restriction on the geometric positions of the tails is imposed. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w}

theorem Fold.propagate {F : Flow} {a b : Idx w}
    (out : F.Outside (f.pos a))
    (cl : ∀ i : Idx w, (a.val ≤ i.val ∧ i.val ≤ b.val) ∨
      (b.val ≤ i.val ∧ i.val ≤ a.val) → F.Clear (f.pos i)) : F.Outside (f.pos b) := by
  by_cases h : a.val = b.val
  · rw [← Fin.ext h]
    exact out
  have t := cl b (by omega)
  by_cases l : a.val < b.val
  · have e : (prev b).val+1 = b.val := by simp [prev]; omega
    refine Flow.Outside.step (u := f.pos (prev b)) ?_ t (f.step _ _ e).symm
    exact propagate out (fun i hi => cl i (by omega))
  have e : b.val+1 = (nextIdx b).val := by simp [nextIdx]; omega
  refine Flow.Outside.step (u := f.pos (nextIdx b)) ?_ t (f.step _ _ e)
  exact propagate out (fun i hi => cl i (by omega))
termination_by b.val-a.val + (a.val-b.val)
decreasing_by all_goals omega

namespace Arc
variable (C : Arc f) {s : ℕ} {j : Idx w}

theorem left_tail (sz : C.hi.val-C.lo.val ≤ s) (long : (2*s+1)^2 < C.lo.val)
    (jlt : j.val < C.lo.val) : C.wind.Outside (f.pos j) := by
  have n : (2*s+1)^2 < (Iio C.lo).card := by rw [Fin.card_Iio]; exact long
  obtain ⟨i,hi,out⟩ := (C.confined sz).escape _ f.avoid n
  rw [mem_Iio,Fin.lt_def] at hi
  refine Fold.propagate out (fun k hk => C.clear ?_)
  rw [C.inside,Fin.le_def,Fin.le_def]
  omega

theorem right_tail (sz : C.hi.val-C.lo.val ≤ s)
    (long : (2*s+1)^2 < w.length-1-C.hi.val)
    (jlt : C.hi.val < j.val) : C.wind.Outside (f.pos j) := by
  have n : (2*s+1)^2 < (Ioi C.hi).card := by rw [Fin.card_Ioi]; exact long
  obtain ⟨i,hi,out⟩ := (C.confined sz).escape _ f.avoid n
  rw [mem_Ioi,Fin.lt_def] at hi
  refine Fold.propagate out (fun k hk => C.clear ?_)
  rw [C.inside,Fin.le_def,Fin.le_def]
  omega

/-- Only the tail after the earlier contact and the tail before the later
contact are needed in each comparison. -/
theorem opposite (D : Arc f)
    (order : C.lo.val < D.lo.val ∧ D.lo.val < C.hi.val ∧ C.hi.val < D.hi.val)
    (csize : C.hi.val-C.lo.val ≤ s) (dsize : D.hi.val-D.lo.val ≤ s)
    (rs : (2*s+1)^2 < w.length-1-C.hi.val) (ls : (2*s+1)^2 < D.lo.val) :
    C.page ≠ D.page := by
  have ic : D.lo ∈ C.span := C.inside.mpr (by simp only [Fin.le_def]; omega)
  have same : C.after D.lo = D.after D.lo := by
    have := D.gap
    simp only [after,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have late : C.hi.val < (D.prior D.lo).val := by
    rw [prior,ite_eq_left rfl]
    omega
  have early : (C.prior D.lo).val < D.lo.val := by
    rw [prior,ite_eq_right (by rw [Fin.ext_iff]; omega)]
    simp [prev]
    omega
  have x := C.right_tail csize rs late
  have y := D.left_tail dsize ls early
  obtain ⟨i,hi⟩ := (C.last ic).ray
  obtain ⟨j,hj⟩ := (D.last D.low).ray
  obtain ⟨k,hk⟩ := (C.next ic).ray
  have t := D.turn D.low
  have ne := D.distinct D.low
  rw [← same] at t ne
  have different : f.pos (C.prior D.lo) ≠ f.pos (D.prior D.lo) := by
    rw [Ne,f.avoid.eq_iff,Fin.ext_iff]
    omega
  have alt := (C.turn ic).separate t hi hj hk different (C.distinct ic) ne x y
  have u := C.left_eq hk
  rw [same] at hk
  have v := D.left_eq hk
  rw [C.left_constant ic] at u
  simp only [page,u,v]
  rcases alt with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q]

end Arc
end TriAPX
