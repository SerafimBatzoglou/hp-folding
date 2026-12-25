module

public import CubicHP.BranchData

/-! Check canonical branch drawings at the origin. The local clearance
y ≥ -1 for doubles uses their compulsory rank two modulo four, on
both tracks. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm
noncomputable section

def baseSum (down moved : Bool) : ℤ :=
  (if down then -1 else 0) - (if moved then 2 else 0)

def Home (p : Site) :=
  X p = 0 ∧ (Y p = 0 ∨ Y p = 1) ∧ Z p ≤ 0

structure Outside (down moved two : Bool) (p : Site) : Prop where
  deep : X p + 2 ≤ Y p
  left : X p ≤ 0
  right : (if two then -1 else 1) ≤ Y p
  low : baseSum down moved ≤ X p + Y p
  high : X p + Y p ≤ baseSum down moved + 3
  layer : two ∨ Z p ≤ 0

def down (n i : ℕ) := decide (top n < i)
def moved (n : ℕ) (xs ys : Tags) (i : ℕ) := decide (Shift.Move n xs ys i)

variable {p : Site} {n i : ℕ} {xs ys : Tags}

theorem Home.inside (a : Home p) (u : i+1 < n) (l : i ≠ top n) :
    Private n i (orient n i p) := by
  obtain ⟨x,y,z⟩ := a
  unfold Private Outer orient row
  split_ifs <;> simp [X,Y,Z] at * <;> omega

theorem clearance (s : Clipped n xs) (ys : Tags) (u : i+1 < n) (l : i ≠ top n)
    (a : (Shift.keep n xs ys i).active) (x : X p ≤ 0)
    (y : (if (Shift.keep n xs ys i).two then -1 else 1) ≤ Y p) :
    X (orient n i p) < top n ∧ 1 ≤ Y (orient n i p) := by
  have k := s.period
  have d : 2 ≤ i ∧ (i ≤ top n ∨ top n+3 ≤ i) ∨ 1 ≤ Y p := by
    split at y
    · rename_i t
      rw [(Shift.alive a).2.2] at t
      have := Shift.rank s t
      unfold top
      omega
    exact .inr y
  unfold orient row top at *
  split_ifs <;> simp [X,Y] at * <;> omega

theorem sums {ys : Tags} (a : (Shift.keep n xs ys i).active) (s : Clipped n xs)
    (u : i+1 < n)
    (q : baseSum (down n i) (moved n xs ys i) ≤ X p + Y p)
    (t : X p + Y p ≤ baseSum (down n i) (moved n xs ys i)+3) :
    start n xs ys i ≤ X (orient n i p)+Y (orient n i p) ∧
      X (orient n i p)+Y (orient n i p) ≤ start n xs ys i+3 := by
  have hd := (Shift.bounded s (Shift.alive a).1).1
  unfold start orient row Shift.lane
  by_cases e : Shift.Move n xs ys i <;> by_cases l : i ≤ top n
  · simp [X,Y,baseSum,down,moved,l,e,show ¬top n < i by omega] at q t ⊢
    omega
  · simp [X,Y,baseSum,down,moved,l,e,show top n < i by omega] at q t ⊢
    omega
  · simp [X,Y,baseSum,down,moved,l,e,show ¬top n < i by omega] at q t ⊢
    omega
  simp [X,Y,baseSum,down,moved,l,e,show top n < i by omega] at q t ⊢
  omega

theorem Outside.inside (s : Clipped n xs) (u : i+1 < n) (l : i ≠ top n)
    (a : (Shift.keep n xs ys i).active)
    (h : Outside (down n i) (moved n xs ys i) (Shift.keep n xs ys i).two p) :
    Exterior n xs ys i (orient n i p) := by
  obtain ⟨r,t⟩ := clearance s ys u l a h.left h.right
  obtain ⟨f,g⟩ := sums a s u h.low h.high
  refine ⟨a,?_,r,t,f,g,h.layer.imp_right ?_⟩
  · have q := h.deep
    unfold orient
    split <;> simp [X,Y] at q ⊢ <;> omega
  intro q
  unfold Outer orient
  split <;> simp [Z] at q ⊢ <;> omega

/-- A drawing in canonical coordinates can be tested independently
of the number of blocks and of the other arm. -/
structure Template (down moved two : Bool) (d : ℕ) (H : ℕ → Prop) (pay : ℕ) (f : Line) :
    Prop extends Run f d where
  first : f 0 = (0,0,0)
  last : f d = (1,1,0)
  inside : ∀ j < d, Home (f j) ∨ Outside down moved two (f j)
  wins : Wins f d H pay

end
end CubicHP.Ratio.Weave
