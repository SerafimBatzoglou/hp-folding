module

public import FccHP.GapCount

/-! The P sites along a marker row all have the same outward normal.
A clean neighborhood turns two such rows into a finite matching window. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T n N : ℕ} {L : Alphabet q k M}
  {x y d v p a u : Site} {l g : ℤ → ℤ} {z j : ℤ} {A B : f.Post L R T}

def GateLine (f : Fold w) (d v x : Site) (n : ℕ) :=
  ∀ i : ℤ, Small n i → f.Sole d (onRow x v i)

theorem GateLine.change (h : f.GateLine d v x n) (e : u = v ∨ u = -v) :
    f.GateLine d u x n := by
  rcases e with rfl|rfl
  · exact h
  · intro i m
    have hit := h (-i) (by unfold Small at *; omega)
    rwa [onRow,neg_zsmul,← zsmul_neg] at hit

theorem Bounded.gate_line (h : f.Bounded x d v p a N k M l g) (mark : Marker l g z)
    (row : -(N : ℤ)+3 < z ∧ z < N-3) (col : -(N : ℤ)+n < j ∧ j < (N : ℤ)-n) :
    f.GateLine d v (h.slab.top.base z j+d) n := by
  have pk := (h.toStrip.peaks row mark).1
  intro i hi
  have site : onRow (h.slab.top.base z j+d) v i = h.slab.top.outer z (j+i) := by
    rw [onRow,Panel.outer,Slab.top_base,Slab.top_base]
    change grid x d v p z j (g z)+d+i • v = grid x d v p z (j+i) (g z)+d
    rw [grid,grid,add_zsmul]; abel
  rw [site]
  exact h.slab.top.peak_sole (by omega) (by unfold Small at hi; omega) pk

theorem Post.gate_line (A : f.Post L R T) (space : n+2*M+6 ≤ R/4) :
    f.GateLine A.dock.d A.dock.v (f.pos A.b.start) n := by
  have := A.dock.row
  have := A.dock.column
  rw [show f.pos A.b.start = A.dock.base+A.dock.d from A.dock.hit]
  exact A.dock.patch.gate_line A.dock.pair.right (by omega) (by unfold Small at *; omega)

theorem Post.window (A : f.Post L R T) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (n+6*M)) (space : n+6*M+6 ≤ R/4)
    (edge : Adj (f.pos A.b.start) y) (high : f.GateLine (-A.dock.d) A.dock.v y n) :
    f.Cut L R T (f.pos A.b.start) y A.dock.d A.dock.v A.dock.p A.dock.q (-(n : ℤ)) n := by
  have := L.bounds
  have := L.large
  have near := f.piece_near A.leg.attached
  have useBox : f.Local L R T (f.pos A.i) ((n+M+1)+4*M) := ok.shrink (by omega)
  refine ⟨scale,A.dock.patch.slab.frame,edge,?_,?_⟩
  · intro i lo hi
    have m : Small n i := ⟨lo,hi⟩
    have atSite := A.gate_line (by omega) _ m
    exact useBox.pp (by omega) scale A.dock.patch
      (box_mono (box_add near (zalong A.dock.patch.slab.frame.axis _ m)) (by omega)) atSite
  · intro i lo hi
    have m : Small n i := ⟨lo,hi⟩
    exact useBox.pp (by omega) scale A.dock.patch (box_mono (box_add
      (box_add near (adj_box edge)) (zalong A.dock.patch.slab.frame.axis _ m)) (by omega)) (high i m)

end FccHP.Fold
