module

public import FccHP.Straight

/-! Reverse both row and axial indices to fix the common slope.
The same physical sites, same word, and same radius are retained. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z j : ℤ}

def revHeight (h : ℤ → ℤ) (z : ℤ) := h (-z) - z

theorem Slope.rev (a : Slope u) : Slope (revHeight u) := by
  intro z
  have e := a (-(z+1))
  rw [show -(z+1)+1 = -z by omega] at e
  unfold revHeight
  omega

theorem Frame.rev (a : Frame d v p q) : Frame d (-v) (d-p) (d-q) := by
  have g := a.reverse.exchange
  have k : q-v = d-p := by rw [show d = p+q-v by rw [a.sum,add_sub_cancel_right]]; abel
  have m : p-v = d-q := by rw [show d = p+q-v by rw [a.sum,add_sub_cancel_right]]; abel
  rwa [k,m] at g

theorem grid_reverse (x d v p : Site) (z j i : ℤ) :
    grid x d (-v) (d-p) z j i = grid x d v p (-z) (-j) (i+z) := by
  rw [grid,grid,zsmul_sub,zsmul_neg,neg_zsmul,neg_zsmul,add_zsmul]
  abel

namespace Fold

theorem Slab.rev (a : f.Slab x d v p q N l u) :
    f.Slab x d (-v) (d-p) (d-q) N (revHeight l) (revHeight u) := by
  refine ⟨a.frame.rev,a.clean,by simpa [revHeight] using a.low0,
    by simpa [revHeight] using a.high0,a.low.rev,a.high.rev,?_⟩
  intro r s m n
  have h := a.columns (-r) (-s) (by unfold Small at *; omega) (by unfold Small at *; omega)
  have bounds := h.width
  refine ⟨by unfold revHeight; omega,?_,?_,?_⟩
  · rw [grid_reverse,revHeight,sub_add_cancel]
    exact h.low
  · rw [grid_reverse,revHeight,sub_add_cancel]
    exact h.high
  · intro t j' k'
    rw [grid_reverse]
    unfold revHeight at *
    exact h.inner _ (by omega) (by omega)

theorem Oriented.rev (a : f.Oriented x d v p q N k l u) :
    f.Oriented x d (-v) (d-p) (d-q) N k (revHeight l) (revHeight u) :=
  ⟨⟨a.slab.rev,a.good,a.length,a.wide⟩,a.long,a.tied⟩

structure Rising (f : Fold w) (x d v p q : Site) (N k : ℕ) (l u : ℤ → ℤ) : Prop
    extends f.Oriented x d v p q N k l u where
  start : u (-1) = u (-2)

theorem Oriented.normalize (a : f.Oriented x d v p q N k l u) :
    f.Rising x d v p q N k l u ∨ f.Rising x d (-v) (d-p) (d-q) N k
      (revHeight l) (revHeight u) := by
  have m := a.long
  have n := a.wide
  rcases a.toStrip.orientation a.long (by unfold Deep; omega) a.toStrip.origin_marker with e|e
  · exact .inl ⟨a,by simpa using e.1⟩
  · have h : u 2 = u 1 - 1 := by simpa using e.2.1
    exact .inr ⟨a.rev,by simp only [revHeight,neg_neg]; omega⟩

end Fold
end FccHP
