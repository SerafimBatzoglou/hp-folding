module

public import HP3D.ReturnPhysical

/-! Accumulate local payments with a shared set of donors. A return's extra sites never include a terminal site of its path. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Layout
open Grid Lower FccHP

def Built (w : Gaps) (s : Set Cell) (x y : Cell) (k : ℕ)
    (base donors : Finset Site) (pay : ℕ) :=
  ∃ B : Finset Site, Lower.Placed w s x y k (base ∪ B) ∧ Disjoint B base ∧
    site x ∉ B ∧ site y ∉ B ∧ 2*pay ≤ volume B + 2*links B donors

variable {a b : Gaps} {s t : Set Cell} {x y z : Cell} {k l u v : ℕ}
  {A B D E : Finset Site}

theorem keep (p : Lower.Placed a s x y k A) (D : Finset Site) :
    Built a s x y k A D 0 :=
  ⟨∅,by simpa,by simp,by simp,by simp,Nat.zero_le _⟩

theorem deliver (p : LocalPath.Delivery a s x y D k u) :
    Built a s x y k ∅ D (a.length - positives a + u) := by
  obtain ⟨o,f,g,h,C,m,r⟩ := p
  refine ⟨C,?_,by simp,?_,?_,r⟩
  · rw [empty_union]
    refine ⟨o,f,g,h,?_⟩
    intro w hw
    obtain ⟨i,⟨_,t,e⟩,l⟩ := m _ hw
    exact ⟨i,by omega,e,l⟩
  · intro b
    obtain ⟨i,⟨d,t,_⟩,l⟩ := m _ b
    have := g i (by omega) 0 (by omega) ((site_injective l).trans f.start.symm)
    omega
  intro b
  obtain ⟨i,⟨_,t,_⟩,l⟩ := m _ b
  have := g i (by omega) _ le_rfl ((site_injective l).trans f.finish.symm)
  omega

theorem Built.mono (p : Built a s x y k A D u) (sub : s ⊆ t)
    (cost : k ≤ l) (base : B ⊆ A) (need : D ⊆ E) (pay : v ≤ u) :
    Built a t x y l B E v := by
  obtain ⟨C,f,g,h,i,r⟩ := p
  exact ⟨C,f.mono sub cost (union_subset_union base (Subset.refl _)),
    Disjoint.mono_right base g,h,i,by have := links_mono (Finset.Subset.refl C) need; omega⟩

theorem Built.reverse (p : Built a s x y k A D u) : Built a.reverse s y x k A D u := by
  obtain ⟨C,f,g,h,i,r⟩ := p
  exact ⟨C,f.reverse,g,i,h,r⟩

theorem Built.settle (p : Built a s x y k A D u) (h : D ⊆ A) :
    ∃ C, Lower.Placed a s x y k C ∧ volume A + 2*u ≤ volume C := by
  obtain ⟨C,f,g,_,_,r⟩ := p
  refine ⟨_,f,?_⟩
  rw [volume_union g.symm,links_comm A C]
  have := links_mono (Finset.Subset.refl C) h
  omega

end Layout

end HP3D.Profile.Runs.Returns
