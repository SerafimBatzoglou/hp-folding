module

public import HP3D.Slab

/-! Two horizontal rows, joined at their right ends. Their common
translation and both row lengths are unrestricted. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def lane (x y z : ℤ) (n : ℕ) : Set Cell :=
  {p | p 2 = z ∧ ((p 1 = y ∧ x ≤ p 0 ∧ p 0 ≤ x+n) ∨
    (y = 0 ∧ p 1 < 0) ∨ (y = 1 ∧ 1 < p 1))}

def bar (x y z : ℤ) (n : ℕ) : Finset Site :=
  (range (n+1)).image fun i : ℕ => site (pt (x+i) y z)

def FitsRow (a : Gaps) := ∃ b, Allocation a b

theorem FitsRow.ascend {a : Gaps} (h : FitsRow a) (x y z : ℤ) (hy : y = 0 ∨ y = 1) :
    Placed a (lane x y z a.length) (pt x y z) (pt (x+a.length) y z)
      (5*a.length) (bar x y z a.length) := by
  obtain ⟨b,h⟩ := h
  let w : Row := ⟨x,y,z,false,hy⟩
  have e := w.placed h
  rw [show w.pointAt 0 = pt x y z by simp [Row.pointAt,Row.along,w]] at e
  apply e.mono _ le_rfl (Finset.Subset.refl _)
  rintro p ⟨l,⟨i,hi,rfl⟩|q⟩
  · exact ⟨l,.inl ⟨rfl,by simp [Row.pointAt,Row.along,w],by simp [Row.pointAt,Row.along,w,hi]⟩⟩
  exact ⟨l,.inr q⟩

theorem FitsRow.descend {a : Gaps} (h : FitsRow a) (x y z : ℤ) (hy : y = 0 ∨ y = 1) :
    Placed a (lane x y z a.length) (pt (x+a.length) y z) (pt x y z)
      (5*a.length) (bar x y z a.length) := by
  obtain ⟨b,h⟩ := h
  let w : Row := ⟨x+a.length,y,z,true,hy⟩
  have e := w.placed h
  rw [show w.pointAt 0 = pt (x+a.length) y z by simp [Row.pointAt,Row.along,w],
      show w.pointAt a.length = pt x y z by simp [Row.pointAt,Row.along,w]] at e
  refine e.mono ?_ le_rfl ?_
  · rintro p ⟨l,⟨i,hi,rfl⟩|q⟩
    · refine ⟨l,.inl ⟨rfl,?_,?_⟩⟩ <;> simp [Row.pointAt,Row.along,w]
      omega
    exact ⟨l,.inr q⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have := mem_range.mp hi
  refine station_mem.mpr ⟨a.length-i,by omega,?_⟩
  simp only [Row.pointAt,Row.along,w,↓reduceIte]
  rw [show x + (a.length : ℤ) - ((a.length-i : ℕ) : ℤ) = x+i by omega]

def aligns (x u y v : ℤ) :=
  (y = 0 ∧ v = 1 ∧ (u = x ∨ u = x-1)) ∨
  (y = 1 ∧ v = 0 ∧ (x = u ∨ x = u-1))

theorem deck {a b : Gaps} (fa : FitsRow a) (fb : FitsRow b) (x y u v z : ℤ) (m : ℕ)
    (e : aligns (x+a.length) (u+b.length) y v) :
    Stack (a ++ [m] ++ b) (pt x y z) (pt u v z) (bar x y z a.length ∪ bar u v z b.length) := by
  have hy : y = 0 ∨ y = 1 := by unfold aligns at e; omega
  have hv : v = 0 ∨ v = 1 := by unfold aligns at e; omega
  have ne : y ≠ v := by unfold aligns at e; omega
  let s := right (x+a.length) y z ∪ right (u+b.length) v z
  have joint : Routes (pt (x+a.length) y z) (pt (u+b.length) v z) s := by
    unfold s
    rcases e with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · exact (turn _ _ _ h).1
    rw [Set.union_comm]
    exact (turn _ _ _ h).2
  have r : ∀ p ∈ lane x y z a.length, p ∈ s → p = pt (x+a.length) y z := by
    intro p h g
    simp only [lane,s,right,Set.mem_union,Set.mem_ofPred_eq] at h g
    exact extCell (by simp; omega) (by simp; omega) h.1
  have l : ∀ p ∈ lane x y z a.length ∪ s, p ∈ lane u v z b.length → p = pt (u+b.length) v z := by
    intro p h g
    simp only [lane,s,right,Set.mem_union,Set.mem_ofPred_eq] at h g
    exact extCell (by simp; omega) (by simp; omega) g.1
  refine ⟨le_rfl,fun _ => ne,?_⟩
  apply (((fa.ascend x y z hy).append (joint m) r).append (fb.descend u v z hv) l).mono
  · intro p h
    simp only [lane,s,right,Set.mem_union,Set.mem_ofPred_eq,slab,exposed,px,py,pz] at h ⊢
    omega
  · simp [Nat.mul_add]; omega
  exact union_subset_union subset_union_left (Subset.refl _)

end HP3D.Lower
