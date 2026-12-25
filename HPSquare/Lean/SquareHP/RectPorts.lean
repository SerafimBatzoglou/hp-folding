module

public import SquareHP.RectRun

/-! Cut a specified edge of the nearest row, including at a corner.
    The second construction needs only even height and works for
    the odd-width wall chamber. -/
@[expose] public section
namespace SquareHP.Draw.Run
variable {w h : ℕ}

theorem edge (x y : ℤ) (a : ℕ) (ha : a+1 < w) (hh : 2 ≤ h) (even : w%2 = 0) :
    Run (x+a,y) (x+a+1,y) (w*h) (rect x y w h) := by
  have left := (row x y (show 0 < a+1 by omega)).reverse
  rw [show x+↑(a+1:ℕ)-1 = x+a by omega] at left
  have middle := columns x (y+1) (show 0 < w by omega) (show 0 < h-1 by omega) even
  have right := (row (x+a+1) y (show 0 < w-(a+1) by omega)).reverse
  rw [show x+a+1+↑(w-(a+1):ℕ)-1 = x+w-1 by omega] at right
  let U (p : Site) := rect x y w h p ∧ (p.2 = y → p.1 ≤ x+a)
  have start : Run (x+a,y) (x+w-1,y+1) (a+1+w*(h-1)) U := by
    apply left.splice middle
    · apply neighbor; dsimp; omega
    all_goals simp only [U,rect]; intros; omega
  have count : w*h = a+1+w*(h-1)+(w-(a+1)) := by
    have : w*h = w*(h-1)+w := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,show h-1+1 = h by omega]
    omega
  rw [count]
  apply start.splice right
  · apply neighbor; dsimp; omega
  all_goals simp only [U,rect]; intros; omega

theorem corner (x y : ℤ) (hw : 2 ≤ w) (hh : 0 < h) (even : h%2 = 0) :
    Run (x,y) (x+1,y) (w*h) (rect x y w h) := by
  have left := column x y hh
  have right := (rows (x+1) y (show 0 < w-1 by omega) hh even).reverse
  rw [show w*h = h+(w-1)*h by rw [Nat.add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,show w-1+1 = w by omega]]
  apply left.splice right
  · apply neighbor; dsimp; omega
  all_goals unfold rect; intros; omega

end SquareHP.Draw.Run
