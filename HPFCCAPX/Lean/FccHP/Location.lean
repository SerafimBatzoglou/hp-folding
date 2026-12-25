module

public import FccHP.OrientedPatch

/-! The center attached to a mandatory H tip must be one of the two
axial neighbors on the marker row. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z j b : ℤ} {i : Idx w}

namespace Rising
variable (a : f.Rising x d v p q N k l u)

def middle (x d v p : Site) (l : ℤ → ℤ) (z j : ℤ) := grid x d v p z j (l z+1)

def Tether (f : Fold w) (y c : Site) :=
  ∃ i t : Idx w, f.pos i = y ∧ f.pos t = c ∧ i ∈ bonded t

include a in
theorem locate_tip {t : ℤ} (m : Deep N t) (mz : Deep N z) (mark : Marker l u z)
    (offset : t = z+1 ∨ t = z-1)
    (mj : -(N : ℤ) < j ∧ j < N) (bounds : l t ≤ b ∧ b ≤ u t)
    (tip : LongTip k i) (eq : f.pos i = grid x d v p t j b) :
    ∃ r : ℤ, 2*j+t-2 ≤ 2*r+z ∧ 2*r+z ≤ 2*j+t+2 ∧
      Tether f (f.pos i) (middle x d v p l z r) := by
  have mt : Small N t := by unfold Deep at m; unfold Small; omega
  have mj' : Small N j := by unfold Small; omega
  have a1 := a.slab.low.control (by have := a.slab.low0; unfold Small; omega) mt
  have a2 := a.slab.high.control (by rw [a.slab.high0]; unfold Small; decide) mt
  have mb : Small (N+2) b := by unfold Small at *; omega
  have near := a.slab.frame.grid_box x mt mj' mb
  have ct := a.slab.columns _ _ mt mj'
  have black : grid x d v p t j b ∈ f.black := by
    rcases (show b = l t ∨ b = u t ∨ (l t < b ∧ b < u t) by omega) with rfl|rfl|e
    · exact ct.low.1
    · exact ct.high.1
    · exact (ct.inner _ e.1 e.2).1
  have bi := f.black_pos.mp (show f.pos i ∈ f.black by rw [eq]; exact black)
  obtain ⟨r,c,h⟩ := a.tied i (by rw [eq]; exact box_mono near (by omega)) bi tip.one
  have e := f.adj_of_along h
  rw [eq] at e
  have g := interior_of_center c (a.slab.clean _ (box_mono (box_add near (adj_box e)) (by omega)))
  obtain ⟨s,n,l1,l2,h',k1,k2,v'⟩ := a.toStrip.locate_center m mj bounds black g e
  have same : s = z := by
    by_contra ne
    have gap := a.toStrip.nearby_thin a.long mz mark (t := s) (by omega) ne
    unfold Marker at h'
    omega
  subst s
  exact ⟨n,k1,k2,i,r,rfl,v',Finset.mem_filter.mpr ⟨bi,h.symm⟩⟩

theorem top_two (mz : -(N : ℤ)+5 < z ∧ z < (N : ℤ)-5)
    (h : Marker l u z) (mj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1) :
    ∃ r : ℤ, (r = j ∨ r = j+1) ∧
      Tether f (a.slab.top.base (z+1) j) (middle x d v p l z r) := by
  have m : Deep N z := by unfold Deep; omega
  obtain ⟨i,g,e,_⟩ := (a.launches m mj h).2.2.1
  rw [Slab.top_base] at e
  have gap := a.slab.gap (z := z+1) (by unfold Small; omega)
  obtain ⟨r,m1,m2,t⟩ := a.locate_tip (j := j) (t := z+1) (b := u (z+1))
    (by unfold Deep; omega) m h (.inl rfl) (by omega) (by omega) g e
  exact ⟨r,by omega,by rw [Slab.top_base,← e]; exact t⟩

theorem bottom_two (mz : -(N : ℤ)+5 < z ∧ z < (N : ℤ)-5)
    (h : Marker l u z) (mj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1) :
    ∃ r : ℤ, (r = j ∨ r = j-1) ∧
      Tether f (a.slab.bottom.base (z-1) j) (middle x d v p l z r) := by
  have m : Deep N z := by unfold Deep; omega
  obtain ⟨i,g,e,_⟩ := (a.launches m mj h).2.2.2
  rw [Slab.bottom_base] at e
  have gap := a.slab.gap (z := z-1) (by unfold Small; omega)
  obtain ⟨r,m1,m2,t⟩ := a.locate_tip (j := j) (t := z-1) (b := l (z-1))
    (by unfold Deep; omega) m h (.inr rfl) (by omega) (by omega) g e
  exact ⟨r,by omega,by rw [Slab.bottom_base,← e]; exact t⟩

end Rising
end FccHP.Fold
