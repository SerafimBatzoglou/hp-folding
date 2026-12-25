module
public import TriAPX.AnchorWall

/-! Estimate every possible wall marker contact time, allowing
arbitrary endpoints throughout the six guard row intervals. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {k : ℕ} {S : GuardScale k}

namespace Schedule
def contains (M : Schedule k) (o : ℕ) (d : Fin 3) (v : Bool) (t : ℕ) :=
  o+M.start d v ≤ t ∧ t ≤ o+M.finish d v

theorem around (M : Schedule k) (d : Fin 3) (v : Bool) (o t : ℕ) (h : M.contains o d v t) :
    o+M.start d v ≤ t ∧ t ≤ o+M.finish d v ∧
    o+M.finish d v ≤ t+(text d k).s ∧ t ≤ o+M.start d v+(text d k).s := by
  unfold contains finish at h
  unfold finish
  omega

theorem b_bounds (M : Schedule k) {o t : ℕ} (h : M.contains o 1 false t) :
    o+M.b ≤ t := h.1

theorem pr_bounds (M : Schedule k) {o t : ℕ} (h : M.contains o 2 true t) :
    o+M.pr ≤ t ∧ t ≤ o+M.pr+(text 2 k).s :=
  ⟨h.1,(M.around 2 true o t h).2.2.2⟩

end Schedule

namespace Anchors
variable (A : Anchors S) (s : ℕ) {o a ar b z j : ℕ}

theorem return_distance (u : (A.schedule s).contains o 0 true ar)
    (v : (A.schedule s).contains o 2 true z) :
    near ((z : ℤ)-ar) A.W.m S.E := by
  have r := A.returning s
  obtain ⟨_,l,h,_⟩ := (A.schedule s).around 0 true o ar u
  obtain ⟨x,y⟩ := (A.schedule s).pr_bounds v
  have := short 0 S
  have := short 2 S
  have := (Timing.wide (S := S) 2).1
  have : 0 < w 2 k := by have := (socket 2 S).1; unfold w; omega
  have := A.small false
  have := S.ample
  have := S.reserve
  unfold near
  omega

theorem front_time (i : Fin (A.n true))
    (lo : o+A.start s ⟨true,i⟩ ≤ j) (hi : j ≤ o+A.last s ⟨true,i⟩)
    (u : (A.schedule s).contains o 0 false a) (v : (A.schedule s).contains o 0 true ar)
    (q : (A.schedule s).contains o 1 false b) (p : (A.schedule s).contains o 2 true z) :
    a < j ∧ j < b ∧ near ((z : ℤ)-ar+1+((j : ℤ)-a)) (A.x true i) (5*S.E) := by
  have back := A.return_distance s v p
  obtain ⟨_,f,g,_⟩ := (A.schedule s).around 0 false o a u
  have w₀ := (A.schedule s).b_bounds q
  have := A.right_edge s i
  refine ⟨by omega,by omega,?_⟩
  have r := A.window s ⟨true,i⟩
  have t := A.prefix_cost true i i.isLt
  have := A.small true
  have := short 0 S
  have := S.ample
  have := S.reserve
  have := (Timing.wide (S := S) 0).1
  have : 0 < w 0 k := by have := (socket 0 S).1; unfold w; omega
  simp only [time,ite_true] at r
  unfold near at back ⊢
  omega

theorem rear_time (i : Fin (A.n false))
    (lo : o+A.start s ⟨false,i⟩ ≤ j) (hi : j ≤ o+A.last s ⟨false,i⟩)
    (v : (A.schedule s).contains o 0 true ar) (p : (A.schedule s).contains o 2 true z) :
    ar < j ∧ j ≤ z ∧ near ((z : ℤ)-j) (A.x false i) (5*S.E) := by
  have back := A.return_distance s v p
  obtain ⟨_,f,g,_⟩ := (A.schedule s).around 0 true o ar v
  have w₀ := ((A.schedule s).pr_bounds p).1
  have := A.left_edge s i
  refine ⟨by omega,by omega,?_⟩
  have r := A.window s ⟨false,i⟩
  have t := A.prefix_cost false i i.isLt
  have := A.small false
  have := short 0 S
  have := S.ample
  have := S.reserve
  simp only [time,Bool.false_eq_true,ite_false] at r
  unfold near at back ⊢
  omega

end Anchors
end TriAPX.Patch
