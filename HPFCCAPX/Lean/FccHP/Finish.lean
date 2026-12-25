module

public import FccHP.Complete

/-! Locate the H end of the piece through an arbitrary site on the
panel, then locate its HHH middle and keep both displacement bounds. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z j i : ℤ} {b : Piece w k M} {r : ℕ}

namespace Panel
variable (a : f.Panel N)

theorem to_finish (mz : Margin N M z) (mj : Margin N M j) (hr : r < b.len)
    (start : a.Pair z j (f.prefixPath b.start r)) :
    ∃ t s, Within z j t s (b.len-r-1) ∧ f.pos b.finish = a.base t s := by
  let p := fun i => f.prefixPath b.start (r+i)
  have walk : f.Alternating (b.len-r) p := by
    intro i h
    exact (b.walk f).alternating (r+i) (by omega)
  have pair : a.Pair z j (p 0) := start
  have len : b.len ≤ M := b.bound
  have mr : Margin N (b.len-r) z := by unfold Margin at *; omega
  have mc : Margin N (b.len-r) j := by unfold Margin at *; omega
  obtain ⟨t,s,e,h⟩ := a.travel mr mc pair walk (show b.len-r-1 < b.len-r by omega)
  change a.Pair t s (f.prefixPath b.start (r+(b.len-r-1))) at h
  rw [show r+(b.len-r-1) = b.len-1 by omega] at h
  change a.Pair t s (f.pos b.finish) at h
  refine ⟨t,s,e,h.resolve_right ?_⟩
  intro eq
  unfold Within at e
  unfold Margin at mz mj
  have col := (a.colors (z := t) (j := s) (by unfold Small; omega) (by unfold Small; omega)).2
  rw [← eq] at col
  exact col (f.black_pos.mpr b.black)

end Panel

namespace Bounded
open Panel Rising
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem finish_center (mz : Deep N z) (mj : -(N : ℤ) < j ∧ j < N)
    (bounds : l z ≤ i ∧ i ≤ u z) (e : f.pos b.finish = grid x d v p z j i) :
    ∃ t s, z-1 ≤ t ∧ t ≤ z+1 ∧ Marker l u t ∧ 2*j+z-2 ≤ 2*s+t ∧ 2*s+t ≤ 2*j+z+2 ∧
      Tether f (f.pos b.finish) (middle x d v p l t s) := by
  have sz : Small N z := by unfold Deep at mz; unfold Small; omega
  have sj : Small N j := by unfold Small; omega
  have low := a.slab.low.control (by have := a.slab.low0; unfold Small; omega) sz
  have high := a.slab.high.control (by rw [a.slab.high0]; unfold Small; decide) sz
  have near : f.pos b.finish ∈ box (3*N+2) x := by
    rw [e]
    exact a.slab.frame.grid_box x sz sj (by unfold Small at *; omega)
  obtain ⟨c,h,r⟩ := a.tied _ (box_mono near (by omega)) b.black b.stop
  have step := f.adj_of_along r
  have g := interior_of_center h (a.slab.clean _ (box_mono (box_add near (adj_box step)) (by omega)))
  have color : f.pos b.finish ∈ f.black := f.black_pos.mpr b.black
  rw [e] at color step
  obtain ⟨t,s,h1,h2,m,h3,h4,eq⟩ := a.toStrip.locate_center mz mj bounds color g step
  exact ⟨t,s,h1,h2,m,h3,h4,b.finish,c,rfl,eq,Finset.mem_filter.mpr ⟨b.black,r.symm⟩⟩

end Bounded
end FccHP.Fold
