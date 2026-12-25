module
public import TriAPX.Arc

/-! Realize a closed backbone arc as a bounded integer flow.
Injectivity supplies the local turn, including at both ends of the arc. -/
@[expose] public section
namespace TriAPX.Arc
open Finset
variable {w : Word} {f : Fold w} {i : Idx w} (C : Arc f)

theorem cancel (z : Site) : ∑ i : Ray, C.current z (move z i) = 0 := by
  by_cases h : ∃ a ∈ C.span, f.pos a = z
  · obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨j,hj⟩ := (C.next ha).ray
    obtain ⟨k,hk⟩ := (C.last ha).ray
    simp only [C.on ha,← hj,← hk,(move_inj _).eq_iff,sum_sub_distrib]
    simp
  have h' : ∀ a ∈ C.span, f.pos a ≠ z := fun a ha eq => h ⟨a,ha,eq⟩
  simp only [C.off h',sum_const_zero]

theorem local_bound (h : i ∈ C.span) {s : ℕ} (sz : C.hi.val-C.lo.val ≤ s) :
    f.pos i ∈ square (f.pos C.lo) s := by
  obtain ⟨a,b⟩ := C.inside.mp h
  have t := f.range_box a
  simp only [Fin.le_def,square,mem_product,mem_Icc] at a b t ⊢
  omega

def wind : Flow where
  val := C.current
  skew z t := by unfold current; omega
  balance := C.cancel
  east := (f.pos C.lo).1 + (C.hi.val-C.lo.val : ℕ)
  stop z e := by
    apply C.off
    intro j hj eq
    have t := C.local_bound hj le_rfl
    rw [eq] at t
    simp only [square,mem_product,mem_Icc] at t
    omega

theorem turn (h : i ∈ C.span) :
    C.wind.Turn (f.pos i) (f.pos (C.prior i)) (f.pos (C.after i)) := C.on h

theorem clear (h : i ∉ C.span) : C.wind.Clear (f.pos i) :=
  C.off fun _ hj eq => h ((f.avoid eq) ▸ hj)

theorem confined {s : ℕ} (sz : C.hi.val-C.lo.val ≤ s) :
    C.wind.Confined (f.pos C.lo) s := by
  intro z hz
  exact C.off fun _ hj e => hz (e ▸ C.local_bound hj sz)

def leftAt (i : Idx w) : ℤ :=
  ∑ q : Ray, if move (f.pos i) q = f.pos (C.after i) then C.wind.face (f.pos i) q else 0

theorem left_eq {q : Ray} (b : move (f.pos i) q = f.pos (C.after i)) :
    C.leftAt i = C.wind.face (f.pos i) q := by
  simp [leftAt,← b,(move_inj _).eq_iff]

theorem advance (h : i ∈ C.span) : C.leftAt i = C.leftAt (C.after i) := by
  have a := (C.rotation h).1
  obtain ⟨q,b⟩ := (C.next h).ray
  obtain ⟨r,d⟩ := (C.next a).ray
  have e : move (f.pos (C.after i)) (opp q) = f.pos (C.prior (C.after i)) := by
    rw [(C.rotation h).2.1,← b,move_back]
  rw [C.left_eq b,C.left_eq d,C.wind.transport,b,(C.turn a).along e d (C.distinct a)]

theorem left_constant {i : Idx w} (h : i ∈ C.span) : C.leftAt i = C.leftAt C.lo := by
  by_cases eq : i = C.lo
  · rw [eq]
  have t := C.rotation h
  have u := C.advance t.2.2.1
  rw [t.2.2.2] at u
  exact u.symm.trans (left_constant t.2.2.1)
termination_by i.val
decreasing_by
  have g := (C.inside.mp h).1
  rw [Fin.le_def] at g
  rw [Fin.ext_iff] at eq
  simp [prior,Fin.ext_iff,eq,prev]
  omega

def page : Bool := decide (C.leftAt C.lo = 0)

end TriAPX.Arc
