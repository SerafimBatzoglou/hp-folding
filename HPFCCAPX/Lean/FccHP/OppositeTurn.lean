module

public import FccHP.AcrossRow

/-! A lower turn removes all crossing options of the facing upper
position. In the skew case this is the position at the midpoint.
The straight case allows the other axial pairing on an all-turn run. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site}

theorem Matched.opposite (high : f.Matched L R T (-d) y) (scale : Scale R T M)
    (frame : Frame d v p a) (low : f.AtGate L R T d x) (edge : Adj x y) :
    f.AxialTurn y v ∨ ∃ m : ℤ, f.PPBond y (x+m • v) ∧
      -1 ≤ dot x v - dot y v + 2*m ∧ dot x v - dot y v + 2*m ≤ 1 :=
  high.options scale frame.invert (by rw [neg_neg]; exact low) (adj_symm edge)

theorem Matched.straight (high : f.Matched L R T (-d) y) (scale : Scale R T M)
    (frame : Frame d v p a) (low : f.AtGate L R T d x) (edge : Adj x y)
    (aligned : dot y v = dot x v) (turn : f.AxialTurn x v) : f.AxialTurn y v := by
  rcases high.opposite scale frame low edge with h|⟨m,pair,_,_⟩
  · exact h
  rw [show m = 0 by omega,zero_zsmul,add_zero] at pair
  exfalso
  rcases turn with e|e
  · rw [pair.symm.unique e,dot_add,dot_self frame.axis] at aligned; omega
  · rw [pair.symm.unique e,dot_sub,dot_self frame.axis] at aligned; omega

theorem Matched.skew (high : f.Matched L R T (-d) y) (scale : Scale R T M)
    (frame : Frame d v p a) (low : f.AtGate L R T d x) (edge : Adj x y)
    (mid : dot y v = dot x v+1) (turn : f.PPBond x (x+v)) : f.AxialTurn y v := by
  rcases high.opposite scale frame low edge with h|⟨m,pair,_,_⟩
  · exact h
  exfalso
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · rw [zero_zsmul,add_zero] at pair
    rw [pair.symm.unique turn,dot_add,dot_self frame.axis] at mid
    omega
  · rw [one_zsmul] at pair
    exact Adj.ne edge (turn.symm.unique pair.symm)

theorem PPBond.midpoint (turn : f.AxialTurn y v) (axis : v ∈ dirs)
    (mid : dot y v = dot x v+1) :
    ∃ z, f.PPBond y z ∧ (dot y v+dot z v = 2*dot x v ∨
      dot y v+dot z v = 2*dot (x+v) v) := by
  rcases turn with e|e
  · exact ⟨_,e,.inr (by rw [dot_add,dot_add,dot_self axis]; omega)⟩
  · exact ⟨_,e,.inl (by rw [dot_sub,dot_self axis]; omega)⟩

end FccHP.Fold
