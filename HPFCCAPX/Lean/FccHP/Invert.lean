module

public import FccHP.PP

/-! The lower face can serve as the upper face after negating the
entire frame. This changes no word indices or physical sites. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {x d v p q s a b : Site}
  {N k M : ℕ} {l u : ℤ → ℤ}

set_option synthInstance.maxSize 1024 in
theorem Frame.axes (h : Frame d v p q) (g : Frame d s a b) :
    s = v ∨ s = -v := by
  have test : ∀ i ∈ dirs, ∀ j ∈ dirs, ¬ Touch i j → ¬ Touch i (-j) →
      ∀ k ∈ dirs, ¬ Touch i k → ¬ Touch i (-k) → k = j ∨ k = -j := by decide +kernel
  exact test _ h.normal _ h.axis h.orth h.orth' _ g.axis g.orth g.orth'

def inverted (u : ℤ → ℤ) (z : ℤ) := -u (-z)

theorem Slope.inverted' (h : Slope u) : Slope (inverted u) := by
  intro z
  have := h (-(z+1))
  rw [show -(z+1)+1 = -z by omega] at this
  unfold inverted
  omega

theorem grid_invert (x d v p : Site) (r j i : ℤ) :
    grid x (-d) (-v) (-p) r j i = grid x d v p (-r) (-j) (-i) := by
  simp only [grid,zsmul_neg,neg_zsmul]

namespace Fold

theorem Strip.invert (h : f.Strip x d v p q N k l u) :
    f.Strip x (-d) (-v) (-p) (-q) N k (inverted u) (inverted l) := by
  have low : l 0 = -1 := by
    have mark := h.origin_marker
    have high := h.slab.high0
    unfold Marker at mark
    omega
  refine ⟨⟨h.slab.frame.negate,h.slab.clean,by simp [inverted,h.slab.high0],
    by simp [inverted,low],h.slab.high.inverted',h.slab.low.inverted',?_⟩,h.good,h.length,h.wide⟩
  intro r j mr mj
  have col := h.slab.columns (-r) (-j) (by unfold Small at *; omega) (by unfold Small at *; omega)
  have gap := col.width
  refine ⟨by unfold inverted; omega,?_,?_,?_⟩
  · rw [grid_invert,inverted,neg_neg,neg_neg]
    exact col.high
  · rw [grid_invert,inverted,neg_neg]
    exact col.low
  · intro i lo hi
    rw [grid_invert]
    unfold inverted at lo hi
    exact col.inner _ (by omega) (by omega)

theorem Bounded.invert (h : f.Bounded x d v p q N k M l u) :
    f.Bounded x (-d) (-v) (-p) (-q) N k M (inverted u) (inverted l) := by
  have long := h.long
  have wide := h.wide
  have near := h.toStrip.nearby_thin long (by unfold Deep; omega) h.toStrip.origin_marker
    (t := 2) (by decide) (by decide)
  have step := (h.toRising.pattern (z := 1) (by unfold Deep; omega)).2
  have n : ¬ Marker l u 2 := by unfold Marker; omega
  rw [show (1 : ℤ)+1 = 2 by decide,flag,ite_eq_right n] at step
  exact ⟨⟨⟨h.toStrip.invert,h.long,h.tied⟩,by simp only [inverted,neg_neg]; omega⟩,h.full⟩

theorem Bounded.under (h : f.Bounded x d v p q N k M l u) (r j : ℤ) :
    h.invert.slab.top.outer (-r) (-j) = h.slab.bottom.outer r j := by
  rw [Slab.top_outer,Slab.bottom_outer,grid_invert,inverted,neg_neg,neg_neg,
    show -(-l r+1) = l r-1 by omega]

end Fold
end FccHP
