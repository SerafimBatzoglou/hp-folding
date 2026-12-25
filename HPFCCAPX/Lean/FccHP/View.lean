module

public import FccHP.Coordinates

/-! Compare the two strips seen from a middle, allowing reversal of
the normal, axial direction, or both. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {C d v p q e s a b : Site} {L W U V : ℤ}
  {k M : ℕ} {c : Piece w k M}

structure View (f : Fold w) (C d v p q : Site) (L W : ℤ) : Prop where
  frame : Frame d v p q
  high : f.Ray C d v p W
  low : f.Ray C (-d) (-v) (-p) L

def Fits (f : Fold w) (c : Piece w k M) (C d v p : Site) (L W : ℤ) :=
  f.Passage c C (-d) (-v) (-p) L ∨ f.Passage c C d v p W

namespace View
variable (h : f.View C d v p q L W)

include h in
theorem turn : f.View C (-d) (-v) (-p) (-q) W L :=
  ⟨h.frame.negate,h.low,by simpa only [neg_neg] using h.high⟩

include h in
theorem match_high (g : f.View C d s a b U V) (axis : s = v ∨ s = -v) :
    W = V ∧ (f.Passage c C d s a V → f.Passage c C d v p W) := by
  have dir := Ray.forward h.frame h.low g.frame g.high axis
  have size := h.high.width_eq g.high dir
  exact ⟨size,fun t => by rw [size]; exact t.change axis dir⟩

include h in
theorem match_both (g : f.View C d s a b U V) (axis : s = v ∨ s = -v) :
    L = U ∧ W = V ∧ (f.Fits c C d s a U V → f.Fits c C d v p L W) := by
  have high := h.match_high (c := c) g axis
  have low := h.turn.match_high (c := c) g.turn
    (by rcases axis with rfl|rfl <;> simp)
  exact ⟨low.1,high.1,fun t => Or.imp low.2 high.2 t⟩

include h in
theorem transfer (g : f.View C e s a b U V) (axis : s = v ∨ s = -v)
    (norm : e = d ∨ e = -d) (path : f.Fits c C e s a U V) :
    f.Fits c C d v p L W := by
  rcases norm with p'|p' <;> subst e
  · exact (h.match_both g axis).2.2 path
  · have k' := (h.turn.match_both g (by rcases axis with rfl|rfl <;> simp)).2.2 path
    simpa only [Fits,neg_neg,or_comm] using k'

end View
end FccHP.Fold
