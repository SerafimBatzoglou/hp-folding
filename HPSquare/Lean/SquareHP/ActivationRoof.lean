module

public import SquareHP.OuterLanes

/-! An outer path going around the activation, with the prescribed
    length even when the square extends backwards over the lane. -/
@[expose] public section
namespace SquareHP.Draw
open Climb

theorem Run.active_outer {h z : ℕ} {l : ℤ} (t : 0 < h) (r : 118 < z)
    (a : l ≤ 0) (b : 118 ≤ l+z+1) :
    Run (0,0) (118,0) (4*(z+1)+2*h-118+1) (roof 118 h z l) := by
  have left := side 0 l t (show 0 < z by omega)
  have right := (side 118 (l+z+1) t (show 0 < z by omega)).reverse
  have top := row l ((h:ℤ)+z+1) (show 0 < z+2 by omega)
  rw [show l+↑(z+2:ℕ)-1 = l+z+1 by omega] at top
  let U (p : Site) := leg 0 l h z p ∨ rect l ((h:ℤ)+z+1) (z+2) 1 p
  have u : Run (0,0) (l+z+1,(h:ℤ)+z+1) (h+((l-0).natAbs+1)+z+(z+2)) U := by
    apply left.splice top
    · apply neighbor; dsimp; omega
    · unfold leg rect; intros; omega
    · exact fun _ h => .inl h
    exact fun _ h => .inr h
  rw [show 4*(z+1)+2*h-118+1 = h+((l-0).natAbs+1)+z+(z+2)+
    (h+((l+z+1-118).natAbs+1)+z) by omega]
  apply u.splice right
  · apply neighbor; dsimp; omega
  · simp only [U,leg,Between,rect]; intros; omega
  · exact fun _ h => h.elim Or.inl (fun w => Or.inr (Or.inl w))
  exact fun _ h => Or.inr (Or.inr h)

theorem active_separate {h z : ℕ} {l : ℤ} (a : l ≤ 0) (b : 118 ≤ l+z+1) (p : Site)
    (outer : roof 118 h z l p) (near : inner 118 (h+1) (l+1) z z p) : False := by
  simp only [roof,leg,Between,rect,inner,chamber,stem,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at *
  omega

theorem rim_separate {d w : ℕ} (a : 3 ≤ d) (b : w < d) (p : Site)
    (outer : rim d p) (near : inner d 0 1 w d p) : False := by
  simp only [rim,rect,inner,chamber,stem,Nat.cast_zero,Nat.cast_one] at *
  omega

end SquareHP.Draw
