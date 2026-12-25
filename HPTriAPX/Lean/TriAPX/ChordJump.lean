module
public import TriAPX.Chord

/-! Away from the retained chord and the chosen wall arcs, all
jumps cancel. On a removed interval the sign depends on which
wall contact occurs first in the word. -/
@[expose] public section
namespace TriAPX.Chord
open Finset
variable {w : Word} {f : Fold w} {P : ContactPair f} (C : Chord P)
  (K : Skips f C.lo C.hi) (top : Bool) {s : ℕ} (tail : Tailed w s)
local macro "chord_order" : tactic =>
  `(tactic| (simp only [min_le_iff,le_max_iff,lt_min_iff,max_lt_iff,
    Ne,Fin.ext_iff,Fin.lt_def,Fin.le_def] at * <;> omega))

include tail

theorem finite {z : Site} (off : z ∉ f.surround s) (i : Ray) :
    C.field K top z i = 0 := by
  have eq : K.correction z i = 0 := sum_eq_zero fun e _ => f.vanishes tail off e i
  simp only [field,f.vanishes tail off,eq,adjust,neg_zero,ite_self,sub_zero]

theorem removed_jump {j : Idx w} (h : C.lo ≤ j ∧ j ≤ C.hi) (n : j ∉ K.keep)
    (off : j ∉ C.walls top) (i : Ray) : jumpAt (C.field K top) (f.pos j) i = 0 := by
  obtain ⟨a,m,u,v⟩ := K.missing h n
  obtain ⟨l,r⟩ := K.within a m
  have p := C.front
  have q := C.rear
  have b := C.inside
  have before : C.x.1 < j := by chord_order
  have after : j < C.y.2 := by chord_order
  obtain ⟨e,g⟩ := C.covers top before after off
  rw [C.jumps,K.removed tail m u v,f.inner_jump (C.closed top) e g]
  unfold lo at l
  unfold hi at r
  unfold adjust
  split
  · rw [f.external_jump tail (a := C.x) (j := j) (by chord_order),
      f.external_jump tail (a := C.y) (j := j) (by chord_order)]
    omega
  rw [f.inner_jump C.hx before (by chord_order),f.inner_jump C.hy (by chord_order) after]
  omega

theorem off_span {j : Idx w} (out : j < C.lo ∨ C.hi < j)
    (off : j ∉ C.walls top) (i : Ray) : jumpAt (C.field K top) (f.pos j) i = 0 := by
  have no : jumpAt K.correction (f.pos j) i = 0 := by
    rw [jumpAt,K.far tail out,K.far tail out,sub_self]
  have p := C.front
  have q := C.rear
  have b := C.first
  have c := C.second
  have n : j ≠ C.x.1 ∧ j ≠ C.y.2 := by
    cases top <;> simp only [walls,Bool.false_eq_true,ite_false,ite_true,mem_union,
      mem_Icc,Fin.le_def,Fin.lt_def,Ne,Fin.ext_iff] at * <;> omega
  rw [C.jumps,no,show C.adjust 0 = 0 by simp [adjust],sub_zero]
  by_cases side : j ≤ C.x.1 ∨ C.y.2 ≤ j
  · rw [f.external_jump tail (C.away top off side),
      f.external_jump tail (a := C.x) (j := j) (by chord_order),f.external_jump tail (a := C.y) (j := j) (by chord_order)]
    omega
  have left : C.x.1 < j := by chord_order
  have right : j < C.y.2 := by chord_order
  obtain ⟨e,g⟩ := C.covers top left right off
  rw [f.inner_jump (C.closed top) e g]
  unfold lo hi at out
  rcases out with l|r
  · rw [f.inner_jump C.hx left (by chord_order),f.external_jump tail (a := C.y) (j := j) (by chord_order)]
    omega
  rw [f.external_jump tail (a := C.x) (j := j) (by chord_order),f.inner_jump C.hy (by chord_order) right]
  omega

theorem flat (z : Site) (out : z ∉ C.border K top) (i : Ray) :
    jumpAt (C.field K top) z i = 0 := by
  by_cases visit : ∃ j, f.pos j = z
  · obtain ⟨j,rfl⟩ := visit
    have off : j ∉ C.walls top := fun m => out (mem_image_of_mem _ (mem_union_left _ m))
    have n : j ∉ K.keep := fun m => out (mem_image_of_mem _ (mem_union_right _ m))
    by_cases h : C.lo ≤ j ∧ j ≤ C.hi
    · exact C.removed_jump K top tail h n off i
    exact C.off_span K top tail (by chord_order) off i
  have n : ∀ j, f.pos j ≠ z := fun j e => visit ⟨j,e⟩
  simp only [C.jumps,K.jump,f.unvisited n,sum_const_zero,adjust,neg_zero,ite_self,sub_zero]

end TriAPX.Chord
