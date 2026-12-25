module

public import FccHP.Family

/-! An H endpoint inside the strip must be on one of two prescribed
rows, or belong to one of two residual sets of size two. -/
@[expose] public section
namespace FccHP.Fold
open Panel Rising
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t L U r s i : ℤ} {b : Piece w k M}

structure Corridor (N M : ℕ) (l u : ℤ → ℤ) (z t L U : ℤ) : Prop where
  markers : Successive l u z t
  ord : L ≤ U
  rows : -(N : ℤ)+M+5 < z ∧ t < (N : ℤ)-M-5
  cols : -(N : ℤ)+M+3 < L ∧ U < (N : ℤ)-M-3

namespace Corridor
variable (c : Corridor N M l u z t L U)
include c

theorem depth (g : z ≤ r ∧ r ≤ t) : -(N : ℤ)+5 < r ∧ r < (N : ℤ)-5 := by
  have := c.rows
  omega

theorem deep (g : z ≤ r ∧ r ≤ t) : Deep N r := by
  have := c.depth g
  unfold Deep
  omega

theorem margin (g : z ≤ r ∧ r ≤ t) : Margin N M r := by
  have := c.rows
  unfold Margin
  omega

theorem axial (g : L ≤ s ∧ s ≤ U) : Margin N M s := by
  have := c.cols
  unfold Margin
  omega

end Corridor

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

def residual (r L U : ℤ) :=
  incident f x d v p l r (L-M-1) (U+M+1) \ a.toRising.mandatory r (L-M-1) (U+M+1)

def stray (z t L U : ℤ) := a.residual z L U ∪ a.residual t L U

theorem stray_bound (c : Corridor N M l u z t L U) : (a.stray z t L U).card ≤ 4 := by
  have ord := c.ord
  have rows := c.rows
  have cols := c.cols
  have lt := c.markers.lt
  apply (Finset.card_union_le _ _).trans
  unfold residual
  rw [a.toRising.segment (by omega) c.markers.left (by omega) (by omega),
    a.toRising.segment (by omega) c.markers.right (by omega) (by omega)]

theorem endpoints (c : Corridor N M l u z t L U) (row : z ≤ r ∧ r ≤ t)
    (col : L-M ≤ s ∧ s ≤ U+M) (bounds : l r ≤ i ∧ i ≤ u r)
    (e : f.pos b.finish = grid x d v p r s i) :
    (r = z+1 ∧ i = u r) ∨ (r = t-1 ∧ i = l r) ∨ f.pos b.finish ∈ a.stray z t L U := by
  have cols := c.cols
  obtain ⟨y,j,lo,hi,mark,l1,l2,h⟩ := a.finish_center (c.deep row) (by omega) bounds e
  have m : y = z ∨ y = t := by
    by_contra! ne
    by_cases small : y < z
    · have gap := a.toStrip.nearby_thin a.long (c.deep ⟨le_rfl,c.markers.lt.le⟩)
        c.markers.left (t := y) (by omega) ne.1
      unfold Marker at mark
      omega
    by_cases large : t < y
    · have gap := a.toStrip.nearby_thin a.long (c.deep ⟨c.markers.lt.le,le_rfl⟩)
        c.markers.right (t := y) (by omega) ne.2
      unfold Marker at mark
      omega
    exact c.markers.gap y (by omega) (by omega) mark
  by_cases p' : f.pos b.finish ∈ a.toRising.mandatory y (L-M-1) (U+M+1)
  · rcases Finset.mem_union.mp p' with eq|eq
    · obtain ⟨_,_,g⟩ := Finset.mem_image.mp eq
      rw [Slab.top_base,e] at g
      obtain ⟨h1,_,h2⟩ := a.slab.frame.grid_eq g
      exact .inl ⟨by omega,by rw [h1] at h2; exact h2.symm⟩
    · obtain ⟨_,_,g⟩ := Finset.mem_image.mp eq
      rw [Slab.bottom_base,e] at g
      obtain ⟨h1,_,h2⟩ := a.slab.frame.grid_eq g
      exact .inr (.inl ⟨by omega,by rw [h1] at h2; exact h2.symm⟩)
  have mem : f.pos b.finish ∈ a.residual y L U := by
    obtain ⟨i',j',bi,bj,g⟩ := h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i',Finset.mem_biUnion.mpr
      ⟨j',centers_mem.mpr ⟨j,Finset.mem_Icc.mpr (by omega),bj⟩,g⟩,bi⟩,p'⟩
  right; right
  rcases m with rfl|rfl
  · exact Finset.mem_union_left _ mem
  · exact Finset.mem_union_right _ mem

end Bounded
end FccHP.Fold
