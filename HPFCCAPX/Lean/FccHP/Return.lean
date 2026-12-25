module

public import FccHP.Windows

/-! Transfer the P-end count to black endpoints on the destination row.
Only two fringes of M axial positions can absorb arrivals outside the
original segment. -/
@[expose] public section
namespace FccHP.Fold.Panel
variable {w : Word} {f : Fold w} {N k M D : ℕ} {z t L U : ℤ} {a : f.Panel N}

namespace Census
variable (c : a.Census k M z t L U D)

noncomputable def optimal := Piece.exactLength (a.reached c.sent t) D

noncomputable def arrivals := c.optimal.image fun b => f.pos b.finish

theorem optimal_mem {b : Piece w k M} :
    b ∈ c.optimal ↔ (b ∈ c.sent ∧ a.Arrives b t) ∧ b.len = D := by
  rw [optimal,Piece.exactLength,Finset.mem_filter,a.reached_mem]

theorem arrivals_count : c.sent.card ≤ c.arrivals.card + D*(M+4)+4 := by
  rw [arrivals,Finset.card_image_of_injective _ (Piece.ends_injective f k M)]
  exact c.few

theorem arrivals_range (mz : Margin N M z) (pad : -(N : ℤ)+M ≤ L ∧ U ≤ (N : ℤ)-M) :
    c.arrivals ⊆ (Finset.Icc (L-M) (U+M)).image (a.base t) := by
  intro y h
  obtain ⟨b,g,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨⟨m,⟨s,e⟩⟩,_⟩ := c.optimal_mem.mp g
  obtain ⟨j,lo,hi,init⟩ := c.starts _ m
  have pos := b.two
  have length : b.len ≤ M := b.bound
  have first : f.prefixPath b.start 0 = a.outer z j := (f.prefix_start _).trans init
  obtain ⟨r,v,d,eq⟩ := a.to_finish mz (j := j) (by unfold Margin; omega)
    (show 0 < b.len by omega) (.inr first)
  have same := (a.unique (z := r) (j := v) (z' := t) (j' := s) (.inl eq) (.inl e)).2
  unfold Within at d
  exact Finset.mem_image.mpr ⟨s,Finset.mem_Icc.mpr (by omega),e.symm⟩

noncomputable def missing := ((Finset.Icc L U).image (a.base t)) \ c.arrivals

theorem missing_bound (ord : L ≤ U) (mz : Margin N M z)
    (pad : -(N : ℤ)+M ≤ L ∧ U ≤ (N : ℤ)-M) :
    c.missing.card ≤ D*(M+4)+4+2*M := by
  let A := (Finset.Icc (L-M) (U+M)).image (a.base t)
  have sub : c.missing ⊆ A \ c.arrivals := by
    intro y h
    obtain ⟨m,g⟩ := Finset.mem_sdiff.mp h
    obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp m
    rw [Finset.mem_Icc] at l
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr (by omega),rfl⟩,g⟩
  have small := Finset.card_le_card sub
  have total : (A \ c.arrivals).card + c.arrivals.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (c.arrivals_range mz pad)
  have rng : A.card ≤ (Finset.Icc (L-M) (U+M)).card := Finset.card_image_le
  have h := c.arrivals_count
  rw [c.count,Int.card_Icc] at h
  rw [Int.card_Icc] at rng
  omega

end Census
end FccHP.Fold.Panel
