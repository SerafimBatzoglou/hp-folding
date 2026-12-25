module

public import FccHP.Predecessor

/-! Recover the source HHH in another chart, with a quantitative
axial bound for further uses of the clock and local label rules. -/
@[expose] public section
namespace FccHP.Fold
open Rising Panel
variable {w : Word} {f : Fold w} {N R T k M : ℕ} {S : Finset (Idx w)}
  {i : Idx w} {b : Piece w k M} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t r y j : ℤ}

namespace Dock
variable (D : f.Dock S R T N i b)

theorem from_center (space : 4*M+6 ≤ N) :
    D.base = f.pos i+D.z • D.p+D.j • D.v := by
  obtain ⟨_,h⟩ := D.at_peak space
  have hi := D.pair.lt
  have pt := D.patch.toRising.upper_point h.start h.deep D.pair (r := D.z)
    (by omega) (by omega) 0 D.j
  rwa [zero_add,zero_add,D.patch.axis_site,zero_zsmul,add_zero] at pt

theorem in_frame (space : 4*M+6 ≤ N) (axis : D.v = v ∨ D.v = -v)
    (dir : D.p = p ∨ D.p = p-v) :
    ∃ m : ℤ, Small (3*M) m ∧ D.base = f.pos i+D.z • p+m • v := by
  have bound := D.column
  have z' := D.row
  unfold Small at bound
  rw [D.from_center space]
  rcases axis with e|e <;> rcases dir with g|g <;> rw [e,g]
  · exact ⟨D.j,by unfold Small; omega,rfl⟩
  · exact ⟨D.j-D.z,by unfold Small; omega,by rw [zsmul_sub,sub_zsmul]; abel⟩
  · exact ⟨-D.j,by unfold Small; omega,by rw [neg_zsmul,zsmul_neg]⟩
  · exact ⟨-D.j-D.z,by unfold Small; omega,by
      simp only [zsmul_sub,zsmul_neg,sub_zsmul,neg_zsmul]; abel⟩

theorem source_row (space : 4*M+6 ≤ N)
    (a : f.Bounded x d v p q N k M l u) (s : Sight N l u y z t j)
    (same : D.d = d) (site : D.base = a.slab.top.base z j) :
    D.z = z-y ∧ ∃ m : ℤ, Small (3*M) (m-j) ∧ f.pos i = middle x d v p l y m := by
  obtain ⟨width,axis,dir⟩ := D.predecessor space a s same site
  obtain ⟨m,bound,eq⟩ := D.in_frame space axis dir
  have lt := s.left.lt
  have back := a.toRising.upper_point s.start s.deep s.left (r := D.z)
    (by omega) (by omega) (j-m) m
  rw [show y+D.z = z by omega,sub_add_cancel,← site,eq] at back
  exact ⟨width,j-m,by unfold Small at *; omega,add_right_cancel (add_right_cancel back)⟩

end Dock
end FccHP.Fold
