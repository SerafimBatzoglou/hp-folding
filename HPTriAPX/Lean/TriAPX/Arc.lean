module
public import TriAPX.Coverage
public import TriAPX.Exterior
public import Mathlib.Order.Interval.Finset.Fin

/-! A simple cycle obtained by closing an interval of the explicit
walk by a single unit edge. -/
@[expose] public section
namespace TriAPX
open Finset

variable {w : Word} {f : Fold w} {i j : Idx w}

theorem Fold.range_box (f : Fold w) {i j : Idx w} (le : i ≤ j) :
    f.pos j ∈ square (f.pos i) (j.val-i.val) := by
  by_cases eq : i = j
  · subst j
    simp [square]
  rw [Fin.le_def] at le
  rw [Fin.ext_iff] at eq
  have a : (prev j).val+1 = j.val := by simp [prev]; omega
  have t := range_box f (i := i) (j := prev j) (Fin.le_def.mpr (by omega))
  have u := f.step _ _ a
  simp only [square,mem_product,mem_Icc] at t ⊢
  simp only [Adj,dirs,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at u
  omega
termination_by j.val
decreasing_by omega

structure Arc {w : Word} (f : Fold w) where
  lo : Idx w
  hi : Idx w
  gap : lo.val+1 < hi.val
  close : Adj (f.pos lo) (f.pos hi)

namespace Arc
variable (C : Arc f)

def after (i : Idx w) : Idx w := if i = C.hi then C.lo else nextIdx i
def prior (i : Idx w) : Idx w := if i = C.lo then C.hi else prev i

def span := Icc C.lo C.hi

theorem inside {i : Idx w} : i ∈ C.span ↔ C.lo ≤ i ∧ i ≤ C.hi := mem_Icc

theorem low : C.lo ∈ C.span := C.inside.mpr ⟨le_rfl,by rw [Fin.le_def]; have := C.gap; omega⟩
theorem high : C.hi ∈ C.span := C.inside.mpr ⟨by rw [Fin.le_def]; have := C.gap; omega,le_rfl⟩

theorem rotation (h : i ∈ C.span) :
    C.after i ∈ C.span ∧ C.prior (C.after i) = i ∧
    C.prior i ∈ C.span ∧ C.after (C.prior i) = i := by
  have := C.gap
  simp only [C.inside,Fin.le_def] at h
  refine ⟨?_,?_,?_,?_⟩
  · rw [C.inside]
    simp only [after,nextIdx,Fin.ext_iff,Fin.le_def]
    split <;> (try simp only) <;> omega
  · by_cases eq : i = C.hi
    · rw [eq,after,ite_eq_left rfl,prior,ite_eq_left rfl]
    have lt : nextIdx i ≠ C.lo := by
      simp only [Ne,Fin.ext_iff,nextIdx] at eq ⊢
      omega
    rw [after,ite_eq_right eq,prior,ite_eq_right lt]
    simp only [Fin.ext_iff,nextIdx,prev] at eq ⊢
    omega
  · rw [C.inside]
    simp only [prior,prev,Fin.ext_iff,Fin.le_def]
    split <;> (try simp only) <;> omega
  by_cases eq : i = C.lo
  · rw [eq,prior,ite_eq_left rfl,after,ite_eq_left rfl]
  have lt : prev i ≠ C.hi := by
    simp only [Ne,Fin.ext_iff,prev] at eq ⊢
    omega
  rw [prior,ite_eq_right eq,after,ite_eq_right lt]
  simp only [Fin.ext_iff,nextIdx,prev] at eq ⊢
  omega

theorem next (h : i ∈ C.span) : Adj (f.pos i) (f.pos (C.after i)) := by
  rw [after]
  split
  · rename_i e
    rw [e]
    exact C.close.symm
  simp only [C.inside,Fin.le_def] at h
  rename_i e
  rw [Fin.ext_iff] at e
  exact f.step _ _ (by simp [nextIdx]; omega)

theorem last (h : i ∈ C.span) : Adj (f.pos i) (f.pos (C.prior i)) := by
  have a := C.next (C.rotation h).2.2.1
  rw [(C.rotation h).2.2.2] at a
  exact a.symm

theorem distinct (h : i ∈ C.span) : f.pos (C.prior i) ≠ f.pos (C.after i) := by
  simp only [C.inside,Fin.le_def] at h
  have := C.gap
  rw [Ne,f.avoid.eq_iff]
  simp only [prior,after,Fin.ext_iff,nextIdx,prev]
  split_ifs <;> (try simp only at *) <;> omega

def arrows : Finset (Site × Site) :=
  C.span.image fun i => (f.pos i,f.pos (C.after i))

def current (z t : Site) : ℤ :=
  (if (z,t) ∈ C.arrows then 1 else 0) - (if (t,z) ∈ C.arrows then 1 else 0)

theorem on (h : i ∈ C.span) (t : Site) :
    C.current (f.pos i) t = (if t = f.pos (C.after i) then 1 else 0) -
      (if t = f.pos (C.prior i) then 1 else 0) := by
  have out : (f.pos i,t) ∈ C.arrows ↔ t = f.pos (C.after i) := by
    simp [arrows,f.avoid.eq_iff,h,eq_comm]
  have back : (t,f.pos i) ∈ C.arrows ↔ t = f.pos (C.prior i) := by
    constructor
    · intro a
      obtain ⟨j,hj,eq⟩ := mem_image.mp a
      obtain ⟨u,v⟩ := Prod.mk.inj eq
      have e := f.avoid v
      subst i
      rw [(C.rotation hj).2.1]
      exact u.symm
    rintro rfl
    exact mem_image.mpr ⟨C.prior i,(C.rotation h).2.2.1,by rw [(C.rotation h).2.2.2]⟩
  simp only [current,out,back]

theorem off {z : Site} (h : ∀ i ∈ C.span, f.pos i ≠ z) (t : Site) : C.current z t = 0 := by
  have out : (z,t) ∉ C.arrows := by
    intro a
    obtain ⟨i,hi,eq⟩ := mem_image.mp a
    exact h i hi (Prod.mk.inj eq).1
  have back : (t,z) ∉ C.arrows := by
    intro a
    obtain ⟨i,hi,eq⟩ := mem_image.mp a
    exact h _ (C.rotation hi).1 (Prod.mk.inj eq).2
  rw [current,ite_eq_right out,ite_eq_right back,sub_self]

end Arc
end TriAPX
