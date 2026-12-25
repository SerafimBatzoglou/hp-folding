module

public import FccHP.Neighbors

/-! Identify the two adjacent widths of a dock in any sufficiently
large chart seeing its source center with the same normal. -/
@[expose] public section
namespace FccHP.Fold.Dock
open Rising Panel
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j : Idx w} {b c : Piece w k M} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t y J : ℤ}
  {A : f.Dock S R T N i b} {B : f.Dock S R T N j c}

theorem origin (A : f.Dock S R T N i b) (space : 2*M+6 ≤ N) :
    ∃ y, Sight N A.l A.u y 0 A.z 0 := by
  obtain ⟨y,r,h⟩ := A.patch.sees (by unfold Margin; omega)
    (j := 0) (by unfold Margin; omega) A.pair.left
  rw [h.right.right_unique A.pair] at h
  exact ⟨y,h⟩

theorem locate (A : f.Dock S R T N i b) (space : 4*M+6 ≤ N)
    (a : f.Bounded x d v p q N k M l u) (s : Sight N l u y z t J)
    (same : A.d = d) (site : f.pos i = middle x d v p l z J) :
    A.z = t-z ∧ (∃ r, Sight N A.l A.u r 0 A.z 0 ∧ -r = z-y) ∧
    ∃ m : ℤ, Small (3*M) m ∧ A.base = a.slab.top.base t (J+m) := by
  obtain ⟨r,h⟩ := A.origin (by omega)
  have view := A.patch.sight_view h
  rw [A.patch.zero,site,same] at view
  have ref := a.sight_view s
  have axis := ref.frame.axes view.frame
  have dir := Ray.forward ref.frame ref.low view.frame view.high axis
  obtain ⟨lo,hi,_⟩ := ref.match_both (c := b) view axis
  obtain ⟨m,bm,e⟩ := A.in_frame space axis dir
  have := s.right.lt
  have g := a.toRising.upper_point s.deep s.stop s.right (r := A.z)
    (by omega) (by omega) J m
  rw [show z+A.z = t by omega] at g
  exact ⟨by omega,⟨r,h,by omega⟩,m,bm,by rw [g,← site,e]⟩

theorem Then.observe (step : A.Then B n) (space : 4*M+n+6 ≤ N) :
    ∃ m : ℤ, Small n m ∧ Sight N A.l A.u 0 A.z (A.z+B.z) (A.j+m) ∧
      f.pos j = middle (f.pos i) A.d A.v A.p A.l A.z (A.j+m) ∧
      ∃ u : ℤ, Small (n+3*M) u ∧ B.base = A.slot B.z u := by
  obtain ⟨m,mh,e⟩ := step.line
  have same : f.pos j = middle (f.pos i) A.d A.v A.p A.l A.z (A.j+m) :=
    e.trans (A.patch.slide A.pair.right _ _).symm
  have := A.column
  have := A.row
  obtain ⟨r,t,s⟩ := A.patch.sees (by unfold Margin; omega)
    (j := A.j+m) (by unfold Small Margin at *; omega) A.pair.right
  rw [s.left.left_unique A.pair] at s
  obtain ⟨hi,_,u,h,e'⟩ := B.locate (by omega) A.patch s step.normal same
  rw [show t = A.z+B.z by omega] at e' s
  exact ⟨m,mh,s,same,m+u,by unfold Small at *; omega,by rw [slot,← add_assoc]; exact e'⟩

end FccHP.Fold.Dock
