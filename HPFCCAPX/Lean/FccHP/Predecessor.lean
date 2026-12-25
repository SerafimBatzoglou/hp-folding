module

public import FccHP.RunOrder

/-! At a shared PP gate the middle just behind its black base
determines both adjacent intervals. -/
@[expose] public section
namespace FccHP.Fold
open Rising Panel
variable {w : Word} {f : Fold w} {N R T k M : ℕ} {S : Finset (Idx w)}
  {i : Idx w} {b : Piece w k M} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t r y j : ℤ}

theorem Successive.left_unique (a : Successive l u z t) (g : Successive l u r t) : z = r := by
  rcases lt_trichotomy z r with h|eq|h
  · exact (a.gap _ h g.lt g.left).elim
  · exact eq
  · exact (g.gap _ h a.lt a.left).elim

theorem Successive.right_unique (a : Successive l u z t) (g : Successive l u z r) : t = r := by
  rcases lt_trichotomy t r with h|eq|h
  · exact (g.gap _ a.lt h a.right).elim
  · exact eq
  · exact (a.gap _ g.lt h g.right).elim

theorem Bounded.behind (a : f.Bounded x d v p q N k M l u) (h : Marker l u z) (j : ℤ) :
    a.slab.top.base z j - d = middle x d v p l z j := by
  unfold Marker at h
  rw [Slab.top_base,← grid_back,show u z-1 = l z+1 by omega]
  rfl

namespace Dock
variable (D : f.Dock S R T N i b)

theorem at_peak (space : 4*M+6 ≤ N) : ∃ r, Sight N D.l D.u 0 D.z r D.j := by
  have z' := D.row
  have j' := D.column
  unfold Small at j'
  obtain ⟨y,t,h⟩ := D.patch.sees (by unfold Margin; omega)
    (j := D.j) (by unfold Margin; omega) D.pair.right
  rw [h.left.left_unique D.pair] at h
  exact ⟨t,h⟩

theorem predecessor (space : 4*M+6 ≤ N)
    (a : f.Bounded x d v p q N k M l u) (s : Sight N l u y z t j)
    (same : D.d = d) (site : D.base = a.slab.top.base z j) :
    D.z = z-y ∧ (D.v = v ∨ D.v = -v) ∧ (D.p = p ∨ D.p = p-v) := by
  obtain ⟨r,h⟩ := D.at_peak space
  have C := D.patch.sight_view h
  have E : middle (f.pos i) D.d D.v D.p D.l D.z D.j = middle x d v p l z j := by
    rw [← D.patch.behind D.pair.right,← a.behind s.right.left,← site]
    exact congrArg (fun s => D.base-s) same
  rw [E,same] at C
  have A := a.sight_view s
  have axis := A.frame.axes C.frame
  have dir := Ray.forward A.frame A.low C.frame C.high axis
  have eq := (A.match_both (c := b) C axis).1
  exact ⟨by omega,axis,dir⟩

end Dock
end FccHP.Fold
