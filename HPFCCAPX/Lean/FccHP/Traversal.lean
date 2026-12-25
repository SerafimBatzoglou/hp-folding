module

public import FccHP.Return

/-! Recover the complete traversal from its actual H endpoint at a
center. The direction of this indexing is always from P to H. -/
@[expose] public section
namespace FccHP.Fold
open Panel
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t L U : ℤ} {i : Idx w}

structure Panel.Traverses (a : f.Panel N) (b : Piece w k M) (z t : ℤ)
    (D : ℕ) (row : ℕ → ℤ) : Prop where
  begins : ∃ j, f.pos b.start = a.outer z j
  ends : a.Arrives b t
  width : b.len = D
  pairs : a.ByPairs b.len (f.prefixPath b.start) row

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

def Upper (z t : ℤ) (i : Idx w) :=
  ∃ b : Piece w k M, b.finish = i ∧
    a.slab.top.Traverses b t (z+1) (2*(t-z).toNat) (fun h => t-h)

def Lower (z t : ℤ) (i : Idx w) :=
  ∃ b : Piece w k M, b.finish = i ∧
    a.slab.bottom.Traverses b z (t-1) (2*(t-z).toNat) (fun h => z+h)

theorem upper_of_arrival (c : Corridor N M l u z t L U)
    (C : a.slab.top.Census k M t (z+1) L U (2*(t-z).toNat))
    (hit : f.pos i ∈ C.arrivals) : a.Upper z t i := by
  obtain ⟨b,m,g⟩ := Finset.mem_image.mp hit
  obtain ⟨⟨h,e⟩,len⟩ := C.optimal_mem.mp m
  obtain ⟨j,lo,hi,init⟩ := C.starts b h
  refine ⟨b,f.unique g,⟨j,init⟩,e,len,?_⟩
  obtain ⟨r,last⟩ := e
  have lt := c.markers.lt
  have rows := c.rows
  have cols := c.cols
  have long : 5 ≤ b.len := by have := b.long; have := a.long; unfold Piece.len; omega
  have bound : b.len ≤ M := b.bound
  exact a.toRising.top_exact (c.deep ⟨le_rfl,lt.le⟩) (c.deep ⟨lt.le,le_rfl⟩) c.markers
    (j := j) (by unfold Margin; omega) (by unfold Margin; omega) (b.walk f) long
    ((f.prefix_start _).trans init) last (by omega)

theorem lower_of_arrival (c : Corridor N M l u z t L U)
    (C : a.slab.bottom.Census k M z (t-1) L U (2*(t-z).toNat))
    (hit : f.pos i ∈ C.arrivals) : a.Lower z t i := by
  obtain ⟨b,m,g⟩ := Finset.mem_image.mp hit
  obtain ⟨⟨h,e⟩,len⟩ := C.optimal_mem.mp m
  obtain ⟨j,lo,hi,init⟩ := C.starts b h
  refine ⟨b,f.unique g,⟨j,init⟩,e,len,?_⟩
  obtain ⟨r,last⟩ := e
  have lt := c.markers.lt
  have rows := c.rows
  have cols := c.cols
  have long : 5 ≤ b.len := by have := b.long; have := a.long; unfold Piece.len; omega
  have bound : b.len ≤ M := b.bound
  exact a.toRising.bottom_exact (c.deep ⟨le_rfl,lt.le⟩) (c.deep ⟨lt.le,le_rfl⟩) c.markers
    (j := j) (by unfold Margin; omega) (by unfold Margin; omega) (b.walk f) long
    ((f.prefix_start _).trans init) last (by omega)

end Bounded
end FccHP.Fold
