module

public import HP3D.Repaired

/-! A pair of repaired rows with a bound on the number of
uncredited H stations. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

def Near (S B : Finset Site) (d : ℕ) := ∃ D : Finset Site, D.card ≤ d ∧ S ⊆ B ∪ D

theorem Near.join {S T B C : Finset Site} {d e k : ℕ} (p : Near S B d) (q : Near T C e)
    (h : d+e ≤ k) : Near (S ∪ T) (B ∪ C) k := by
  obtain ⟨D,u,v⟩ := p
  obtain ⟨E,r,t⟩ := q
  refine ⟨D ∪ E,le_trans (card_union_le ..) (by omega),?_⟩
  intro a l
  rcases mem_union.mp l with s|s
  · have := v s
    simp only [mem_union] at this ⊢
    tauto
  have := t s
  simp only [mem_union] at this ⊢
  tauto

variable {a : Gaps} {m : ℕ}

theorem Ready.up (h : Ready a m) (x y z : ℤ) (hy : y = 0 ∨ y = 1) :
    ∃ B, Placed a (lane x y z a.length) (pt x y z) (pt (x+a.length) y z)
      (5*a.length) B ∧ Near (bar x y z a.length) B (Menu.ones m a.length) := by
  let w : Row := ⟨x,y,z,false,hy⟩
  obtain ⟨B,e,l⟩ := w.repaired h
  rw [show w.pointAt 0 = pt x y z by simp [Row.pointAt,Row.along,w]] at e
  refine ⟨B,e.mono ?_ le_rfl (Subset.refl _),_,w.loss_size _ _,l⟩
  rintro p ⟨p0,⟨i,hi,rfl⟩|q⟩
  · exact ⟨p0,.inl ⟨rfl,by simp [Row.pointAt,Row.along,w],by simp [Row.pointAt,Row.along,w,hi]⟩⟩
  exact ⟨p0,.inr q⟩

theorem Ready.down (h : Ready a m) (x y z : ℤ) (hy : y = 0 ∨ y = 1) :
    ∃ B, Placed a (lane x y z a.length) (pt (x+a.length) y z) (pt x y z)
      (5*a.length) B ∧ Near (bar x y z a.length) B (Menu.ones m a.length) := by
  let w : Row := ⟨x+a.length,y,z,true,hy⟩
  obtain ⟨B,e,l⟩ := w.repaired h
  rw [show w.pointAt 0 = pt (x+a.length) y z by simp [Row.pointAt,Row.along,w],
      show w.pointAt a.length = pt x y z by simp [Row.pointAt,Row.along,w]] at e
  refine ⟨B,e.mono ?_ le_rfl (Subset.refl _),_,w.loss_size _ _,?_⟩
  · rintro p ⟨p0,⟨i,hi,rfl⟩|q⟩
    · refine ⟨p0,.inl ⟨rfl,?_,?_⟩⟩ <;> simp [Row.pointAt,Row.along,w]
      omega
    exact ⟨p0,.inr q⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have := mem_range.mp hi
  apply l
  refine station_mem.mpr ⟨a.length-i,by omega,?_⟩
  simp only [Row.pointAt,Row.along,w,↓reduceIte]
  rw [show x + (a.length : ℤ) - ((a.length-i : ℕ) : ℤ) = x+i by omega]

theorem paired {b : Gaps} {n : ℕ} (fa : Ready a m) (fb : Ready b n) (x y u v z : ℤ) (r0 : ℕ)
    (e : aligns (x+a.length) (u+b.length) y v) :
    ∃ B, Stack (a ++ [r0] ++ b) (pt x y z) (pt u v z) B ∧
    Near (bar x y z a.length ∪ bar u v z b.length) B
      (Menu.ones m a.length + Menu.ones n b.length) := by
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
  obtain ⟨B,p,sb⟩ := fa.up x y z hy
  obtain ⟨C,q,sc⟩ := fb.down u v z hv
  refine ⟨B ∪ C,⟨le_rfl,fun _ => ne,?_⟩,sb.join sc le_rfl⟩
  apply ((p.append (joint r0) r).append q l).mono
  · intro w h
    simp only [lane,s,right,Set.mem_union,Set.mem_ofPred_eq,slab,exposed,px,py,pz] at h ⊢
    omega
  · simp [Nat.mul_add]; omega
  exact union_subset_union subset_union_left (Subset.refl _)

end HP3D.Lower
