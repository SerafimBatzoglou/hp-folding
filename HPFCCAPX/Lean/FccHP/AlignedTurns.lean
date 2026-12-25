module

public import FccHP.TurnMatch

/-! At zero skew use the first site of a lower turn and the second
site of an upper turn. This fixes a consistent local pairing even
when the two all-turn runs use opposite phases. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {l u i j r s : ℤ}

def AlignedPair (f : Fold w) (x y v : Site) (i j : ℤ) :=
  f.TurnAt x v i ∧ f.TurnAt y v j ∧ (j = i ∨ j = i-1)

theorem AlignedPair.unique (axis : v ∈ dirs) (g : f.AlignedPair x y v i j)
    (h : f.AlignedPair x y v i r) : j = r :=
  TurnAt.separate axis g.2.1 h.2.1 (by have := g.2.2; have := h.2.2; omega)

theorem AlignedPair.injective (axis : v ∈ dirs) (g : f.AlignedPair x y v i j)
    (h : f.AlignedPair x y v r j) : i = r :=
  TurnAt.separate axis g.1 h.1 (by have := g.2.2; have := h.2.2; omega)

theorem AlignedPair.order (axis : v ∈ dirs) (g : f.AlignedPair x y v i j)
    (h : f.AlignedPair x y v r s) (lt : i < r) : j < s := by
  have ne : j ≠ s := by rintro rfl; exact lt.ne (AlignedPair.injective axis g h)
  have := g.2.2
  have := h.2.2
  omega

theorem PairedTurn.order (axis : v ∈ dirs) (g : f.PairedTurn x y v i j)
    (h : f.PairedTurn x y v r s) (lt : i < r) : j < s := by
  have ne : j ≠ s := by rintro rfl; exact lt.ne (PairedTurn.unique axis g.rev h.rev)
  have := g.2.2
  have := h.2.2
  omega

namespace Cut
variable (c : f.Cut L R T x y d v p a l u)
include c

theorem straight_match (aligned : dot y v = dot x v) (lo : l ≤ i) (hi : i < u)
    (turn : f.TurnAt x v i) : ∃! j, f.AlignedPair x y v i j := by
  suffices ∃ j, f.AlignedPair x y v i j by
    obtain ⟨j,h⟩ := this
    exact ⟨j,h,fun _ g => AlignedPair.unique c.frame.axis g h⟩
  rcases c.straight aligned lo hi turn with h|h
  · exact ⟨i,turn,h,.inl rfl⟩
  · exact ⟨i-1,turn,h,.inr rfl⟩

theorem straight_inverse (aligned : dot y v = dot x v) (lo : l ≤ j) (hi : j < u)
    (turn : f.TurnAt y v j) : ∃! i, f.AlignedPair x y v i j := by
  suffices ∃ i, f.AlignedPair x y v i j by
    obtain ⟨i,h⟩ := this
    exact ⟨i,h,fun _ g => AlignedPair.injective c.frame.axis g h⟩
  have lo' : l ≤ j+1 := by omega
  have hi' : j+1 ≤ u := by omega
  have back : f.AxialTurn (onRow y v (j+1)) v := by
    right
    rw [← onRow.prev,add_sub_cancel_right]
    exact PPBond.symm turn
  have hit := (c.rev.high _ lo' hi').straight c.scale c.frame.invert (c.rev.low _ lo' hi').1
    (onRow.adj (adj_symm c.edge) v (j+1))
    (by rw [onRow.project c.frame.axis,onRow.project c.frame.axis,aligned]) back
  rcases hit.index with h|h
  · exact ⟨j+1,h,turn,.inr (by omega)⟩
  · rw [add_sub_cancel_right] at h
    exact ⟨j,h,turn,.inl rfl⟩

end Cut
end FccHP.Fold
