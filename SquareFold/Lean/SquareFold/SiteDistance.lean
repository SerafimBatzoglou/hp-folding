module

public import SquareFold.SiteLift

/-! Distances between consecutive representatives in one inward
order. The previous unit may end two steps past its representative. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

structure Forward (n a c d : ℤ) : Prop where
  pos : 0 < d
  bound : d < n
  jump : d=c-a ∨ d=c-a+n

def Consecutive (s : Finset ℤ) (c d : ℤ) :=
  ∀ r ∈ heads s, r<c → c-r < d → False

variable {s t : Finset ℤ} {n a c d x u : ℤ} {P : ℤ → Prop}

theorem prior_tip (h : c ∈ heads s) (q : c-2 ∈ s) :
    ∃ r ∈ heads s, r+extra s r=c-2 := by
  have m := rep_mem q
  refine ⟨_,m,?_⟩
  unfold rep
  split
  · rename_i p
    rw [extra,ite_eq_left p]
    omega
  rw [extra,ite_eq_right (Finset.mem_filter.mp h).2,add_zero]

namespace Frame

theorem stride (f : Frame s t n P) (i : a ∈ heads s) (j : c ∈ heads s)
    (q : Forward n a c d) :
    2 ≤ d-extra s a ∧ (d-extra s a)%2=0 := by
  have := f.same (head_mem i) (head_mem j)
  have := f.even
  have := f.width (head_mem i) (head_mem j)
  obtain ⟨_,_,_⟩ := q
  have ne : a=c-2 → a ∉ pairs s := fun e => e.symm ▸ (Finset.mem_filter.mp j).2
  rcases extra_cases s a with ⟨l,m⟩|⟨l,m⟩
  · have : a ≠ c-2 := fun p => ne p m
    omega
  omega

theorem short (f : Frame s t n P) (i : a ∈ heads s) (j : c ∈ heads s)
    (q : Forward n a c d) (con : Consecutive s c d) :
    c-2 ∈ s ↔ d-extra s a=2 := by
  obtain ⟨lo,ev⟩ := f.stride i j q
  have := f.width (head_mem i) (head_mem j)
  have := q.jump
  have := extra_cases s a
  constructor
  · intro m
    obtain ⟨r,h,e⟩ := prior_tip j m
    have := extra_cases s r
    have bound : d ≤ c-r := by
      by_contra! lt
      exact con _ h (by omega) lt
    by_cases eq : a=r
    · subst r
      omega
    have ne : c-2 ≠ a ∨ r ≠ c-4 := by
      by_contra! bad
      have p : r ∈ pairs s := by
        rcases extra_cases s r with q|q
        · exact q.2
        omega
      apply (Finset.mem_filter.mp i).2
      rwa [show a-2=r by omega]
    omega
  intro short
  rw [show c-2=a+extra s a by omega]
  exact tip_mem i

theorem entry (f : Frame s t n P) (i : a ∈ heads s) (j : c ∈ heads s)
    (q : Forward n a c (x-u)) (con : Consecutive s c (x-u)) :
    Entry s c x (u+extra s a) 0 := by
  refine ⟨fun _ => ?_,by intro; omega⟩
  rw [show x-(u+extra s a)=x-u-extra s a by omega]
  exact ⟨(f.stride i j q).1,(f.stride i j q).2,f.short i j q con⟩

end Frame
end SquareFold.Sites
