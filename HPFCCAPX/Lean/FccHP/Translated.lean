module

public import FccHP.Landing

/-! Move marker tests and the new landing point back into the two
charts of the original crossing. -/
@[expose] public section
namespace FccHP.Fold.Dock
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j : Idx w} {b c : Piece w k M} {r s t a m z : ℤ}
  (A : f.Dock S R T N i b) (B : f.Dock S R T N j c)

abbrev slot (z a : ℤ) := A.patch.slab.top.base (A.z+z) (A.j+a)

theorem slot_eq (z a : ℤ) : A.slot z a = grid A.base A.d A.v A.p z a (A.height z) :=
  (grid_recenter _ _ _ _ _ _ _ _ _).symm

theorem deep (space : 2*M+n+10 ≤ N) (m : Small n z) : Deep N (A.z+z) := by
  have := A.row
  unfold Small at m
  unfold Deep
  omega

theorem drop (mz : Deep N (A.z+z)) :
    A.height (z+1) = A.height z-1 ↔ Marker A.l A.u (A.z+z) := by
  unfold height relative
  rw [← add_assoc,(A.patch.toRising.pattern mz).1,flag]
  split
  · rename_i h; exact iff_of_true (by omega) h
  · rename_i h; exact iff_of_false (by omega) h

theorem span (mz : Deep N (A.z+z)) (h : Successive A.l A.u A.z (A.z+z)) :
    FlatSpan A.height z := by
  have ord := h.lt
  have lo : Deep N A.z := by
    have := A.row
    unfold Deep at *
    omega
  have gap := A.patch.toRising.apart lo mz h
  have rows (r : ℤ) (mr : 1 ≤ r) (hr : r ≤ z) : A.height r = -1 := by
    have m := A.patch.toRising.upper_flat lo mz h (r := A.z+r) (by omega) (by omega)
    have top := h.left
    unfold Marker at top
    unfold height relative
    omega
  have e := (A.drop mz).mpr h.right
  exact ⟨by omega,rows,by have := rows z (by omega) le_rfl; omega⟩

theorem shift_back (h : A.Cross B n r s t) (mz : Small n z) (ma : Small n a) :
    ∃ l, Small (2*n) l ∧
      grid B.base (-A.d) (-A.v) (-A.p) z a (B.height z) = B.slot z l := by
  have axis : B.v = -A.v ∨ B.v = - -A.v := by rw [neg_neg]; exact h.axis.symm
  obtain ⟨l,ml,eq⟩ := Crest.reindex (x := B.base) (d := B.d) (h := B.height)
    (le_refl (2*n)) axis h.forward mz ma
  refine ⟨l,ml,?_⟩
  rw [B.slot_eq,← eq,h.normal]

end FccHP.Fold.Dock
