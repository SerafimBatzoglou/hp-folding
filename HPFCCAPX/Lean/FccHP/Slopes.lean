module

public import FccHP.Contact

/-! Incompatible long slopes already conflict at the third forward
row of the opposite peak. Only the two sites just outside the first
black exit are needed. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q s a b : Site}
  {h g : ℤ → ℤ} {n m : ℕ} {r j i : ℤ}

namespace Contact
variable (c : Contact x y d v p r j i)

include c in
theorem initial (A : f.Crest x d v p q n h) : i-h r = 3 := by
  have l := c.row
  have e := c.height
  rcases (show r = -1 ∨ r = 0 ∨ r = 1 by omega) with u|u|u <;> subst r
  · rw [A.back]; omega
  · rw [A.zero]; omega
  · rw [A.ahead 1 (by decide) (by decide)]; omega

include c in
theorem conflict (A : f.Crest x d v p q n h) (B : f.Crest y (-d) (-v) (-q) (-p) m g)
    (room : 4 ≤ n) (wide : 3 ≤ m) : False := by
  have l := c.row
  have axial := c.col
  have high := c.height
  have base := (B.side 3 0 (by unfold Small; omega) (by unfold Small; omega)).1.1
  have e : grid y (-d) (-v) (-q) 3 0 (g 3) = grid x d v p (r+3) (j-3) (i-2) := by
    have eq : q = d+v-p := by rw [← A.frame.sum]; abel
    rw [B.ahead 3 (by decide) (by decide),c.place,grid,grid,grid,zero_zsmul,eq,
      add_zsmul,sub_zsmul,sub_zsmul]
    abel
  rw [e] at base
  have flat := A.ahead (r+3) (by omega) (by omega)
  have sep := A.separation (by unfold Small; omega) (by unfold Small; omega) base (by omega)
  omega

include c in
theorem align (A : f.Crest x d v p q n h) (B : f.Crest y (-d) s a b n g)
    (room : 2*m ≤ n) (wide : 4 ≤ m) :
    (s = v ∨ s = -v) ∧ (a = -p ∨ a = -p- -v) ∧
      f.Crest y (-d) (-v) (-p) (-q) m g := by
  have axis := A.frame.negate.axes B.frame
  have s' : s = v ∨ s = -v := by rw [neg_neg] at axis; exact axis.symm
  rcases A.frame.negate.same_normal B.frame with h1|h1|h1|h1
  · exact ⟨s',.inl h1,B.reframe room A.frame.negate axis (.inl h1)⟩
  · exact ⟨s',.inr h1,B.reframe room A.frame.negate axis (.inr h1)⟩
  · exact (c.conflict A (B.reframe room A.frame.negate.exchange axis (.inl h1)) (by omega) (by omega)).elim
  · exact (c.conflict A (B.reframe room A.frame.negate.exchange axis (.inr h1)) (by omega) (by omega)).elim

end Contact
end FccHP.Fold
