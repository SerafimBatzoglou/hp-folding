module

public import HP3D.DepthDirections

/-! Every consecutive pair of rows realizes its transverse estimate in expectation, on one common interval of abscissae. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

def strip (W w : ℕ) := Finset.Icc ((w:ℤ)+1-W) (W:ℤ)

theorem strip_length (W w : ℕ) : (strip W w).card=2*W-w := by
  rw [strip,Int.card_Icc]
  omega

structure Ready {k : ℕ} (p : ℕ → ℝ) (δ : ℝ) (W w s : ℕ) (r : Row k) : Prop where
  width : W ≤ r.len
  shifts : W+s ≤ w
  fit : r.len+s ≤ w
  uniform : Frequent k p δ s r.posts

variable {k W w s : ℕ} {p : ℕ → ℝ} {δ : ℝ} {r t : Row k}
  {ι : Type} [Fintype ι] [DecidableEq ι] [NeZero s] {i j : ι}

theorem transverse_paid (g : Ready p δ W w s r) (h : Ready p δ W w s t)
    (v : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (d : 0 ≤ δ) (e : j ≠ i) (z : ℤ) :
    (strip W w).card*(transverse k p - 2*δ*(3*k+2)) ≤
      expect (fun a : ι → Fin s => (links (shiftedSites r z i a)
        (shiftedSites t (z+1) j a):ℝ)) := by
  let I := strip W w ×ˢ Crossings.directions k
  have u : (∑ x ∈ I, Crossings.due p δ x.2) =
      (strip W w).card*(transverse k p - 2*δ*(3*k+2)) := by
    simp only [I,sum_product,Crossings.total,sum_const,nsmul_eq_mul]
  rw [← u]
  apply pay_links _ _ (Crossings.edge z) _ (Crossings.inject _).injOn
  rintro ⟨x,y⟩ b
  obtain ⟨l,m⟩ := mem_product.mp b
  change y ∈ Crossings.directions k at m
  obtain ⟨f,o⟩ := mem_Icc.mp l
  obtain ⟨c,a,b₁,b₂⟩ := Crossings.bounds m
  have := g.width
  have := h.width
  have := g.shifts
  have r₀ := visible g.uniform i (X:=x) (by omega) (by omega) c z
  have r₁ := visible h.uniform j (X:=x-Crossings.offset y) (by omega) (by omega) a (z+1)
  exact r₀.cross r₁ d (v _) (v _) e (Crossings.adjacent _ _ _)

end

end HP3D.Profile.Runs.Depth
