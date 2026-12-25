module

public import SquareHP.InnerLanes

/-! Vertical stems, shoulders and a top bar for the outer lane.
    A shoulder may have zero edge length in either orientation. -/
@[expose] public section
namespace SquareHP.Draw
open Climb

def leg (a b : ℤ) (h z : ℕ) (p : Site) :=
  (p.1 = a ∧ 0 ≤ p.2 ∧ p.2 < h) ∨ (p.2 = h ∧ Between a b p.1) ∨
  (p.1 = b ∧ (h:ℤ) < p.2 ∧ p.2 ≤ (h:ℤ)+z)

def roof (d h z : ℕ) (l : ℤ) (p : Site) :=
  leg 0 l h z p ∨ rect l ((h:ℤ)+z+1) (z+2) 1 p ∨ leg d (l+z+1) h z p

def rim (d : ℕ) (p : Site) :=
  rect 0 0 1 d p ∨ rect 0 d (d+1) 1 p ∨ rect d 0 1 d p

namespace Run

theorem bar (a b y : ℤ) :
    Run (a,y) (b,y) ((b-a).natAbs+1) (fun p => p.2 = y ∧ Between a b p.1) := by
  by_cases h : a ≤ b
  · have r := row a y (show 0 < (b-a).natAbs+1 by omega)
    rw [show a+↑((b-a).natAbs+1:ℕ)-1 = b by omega] at r
    apply r.weaken
    unfold rect Between
    intros; omega
  have r := (row b y (show 0 < (b-a).natAbs+1 by omega)).reverse
  rw [show b+↑((b-a).natAbs+1:ℕ)-1 = a by omega] at r
  apply r.weaken
  unfold rect Between
  intros; omega

theorem side (a b : ℤ) {h z : ℕ} (t : 0 < h) (r : 0 < z) :
    Run (a,0) (b,(h:ℤ)+z) (h+((b-a).natAbs+1)+z) (leg a b h z) := by
  let U (p : Site) := rect a 0 1 h p ∨ (p.2 = h ∧ Between a b p.1)
  have u : Run (a,0) (b,h) (h+((b-a).natAbs+1)) U := by
    apply (column a 0 t).splice (bar a b h)
    · apply neighbor; dsimp; omega
    · unfold rect; intros; omega
    · exact fun _ h => .inl h
    exact fun _ h => .inr h
  have v := column b (h+1) r
  rw [show (h:ℤ)+1+z-1 = (h:ℤ)+z by omega] at v
  apply u.splice v
  · apply neighbor; dsimp; omega
  all_goals simp only [U,rect,leg,Between]; intros; omega

theorem box_outer {d : ℕ} (hd : 0 < d) : Run (0,0) (d,0) (3*d+1) (rim d) := by
  have u := row 0 (d:ℤ) (show 0 < d+1 by omega)
  rw [show 0+↑(d+1:ℕ)-1 = (d:ℤ) by omega] at u
  have v : Run (0,0) (d,d) (d+(d+1)) (fun p => rect 0 0 1 d p ∨ rect 0 d (d+1) 1 p) := by
    apply (column 0 0 hd).splice u
    · apply neighbor; dsimp; omega
    · unfold rect; intros; omega
    · exact fun _ h => .inl h
    exact fun _ h => .inr h
  rw [show 3*d+1 = d+(d+1)+d by omega]
  apply v.splice (column d 0 hd).reverse
  · apply neighbor; dsimp; omega
  all_goals simp only [rim,rect]; intros; omega

end Run
end SquareHP.Draw
