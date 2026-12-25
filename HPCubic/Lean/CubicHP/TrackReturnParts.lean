module

public import CubicHP.TrackVia

/-! The two halves of tiles.return_corner. Both vertical detours
may disappear at the shortest legal gap. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def returnFront (u d : ℕ) :=
  via (ramp u) u (arch 0 2 1 2 (-1) (u+1) (d-1-1)) (d-1)
    (Double.join (fun _ => (1,1,-1)) (d-1) (fun _ => (1,1,0)))

def lastThree (n : ℕ) :=
  Double.join (fun _ => (0,2,0)) (n-2)
    (Double.join (fun _ => (1,2,0)) (n-1) (fun _ => (2,2,0)))

def returnRear (d n : ℕ) :=
  via (fun _ => (0,1,0)) (d+1) (arch (-1) 1 (-1) 2 0 (d+1+1) (n-2-1)) (n-2)
    (lastThree n)

def returning (u d n : ℕ) := Double.join (returnFront u d) d (returnRear d n)

def FrontSpace (p : Site) :=
  (X p = 0 ∧ Y p = 0 ∧ Z p ≤ 0) ∨
  (0 ≤ X p ∧ X p ≤ 1 ∧ 1 ≤ Y p ∧ Y p ≤ 2 ∧ Z p ≤ -1) ∨ p = diag 1

def RearSpace (p : Site) :=
  (X p = -1 ∧ 1 ≤ Y p ∧ Y p ≤ 2 ∧ Z p ≤ 0) ∨ p = ((0,1,0) : Site) ∨
    p = ((0,2,0) : Site) ∨ p = ((1,2,0) : Site) ∨ p = diag 2

structure Returning (u d n : ℕ) : Prop where
  first : 2 ≤ u
  even : u%2 = 0
  gap : u+2 ≤ d
  middle : d%2 = 0
  long : d+4 ≤ n
  endEven : n%2 = 0

variable {u d n : ℕ}

theorem return_front_arc (p : 2 ≤ u) (e : u%2 = 0) (l : u+2 ≤ d) (h : d%2 = 0) :
    Arc (returnFront u d) 0 d (0,0,0) (1,1,0) FrontSpace := by
  have t := (Arc.one (d-1) (1,1,-1)).chain (Arc.one d (1,1,0))
    (by omega) (by decide) (by intro v a b; rw [a] at b; revert b; decide)
  have m (z : u+1 < d-1) :=
    arch_arc 0 2 1 2 (-1) (a := u+1) (b := d-1-1) (by omega) (by omega) (by decide)
  have v := (ramp_arc p e).via t (by omega) m (by decide) (by decide) (by decide)
    (by intro q a b; unfold Columns at b; omega)
    (by intro q a b; rcases b with rfl|rfl <;> simp [X] at a)
    (by intro q a b; rcases b with rfl|rfl <;> simp [Columns,X,Y,Z] at a)
  apply v.region
  intro q g
  rcases g with a|b|rfl|rfl
  · unfold FrontSpace; omega
  · unfold Columns at b; unfold FrontSpace; omega
  · right; left; decide
  exact .inr (.inr rfl)

theorem last_three_arc (e : 2 ≤ n) :
    Arc (lastThree n) (n-2) n (0,2,0) (2,2,0) (fun p =>
      p = ((0,2,0) : Site) ∨ p = ((1,2,0) : Site) ∨ p = diag 2) := by
  have y := (Arc.one (n-1) (1,2,0)).chain (Arc.one n (2,2,0)) (by omega) (by decide)
    (by intro p x v; rw [x] at v; revert v; decide)
  apply (Arc.one (n-2) (0,2,0)).chain y (by omega) (by decide)
  intro p x v
  rw [x] at v
  revert v
  decide

theorem return_rear_arc (h : d%2 = 0) (l : d+4 ≤ n) (e : n%2 = 0) :
    Arc (returnRear d n) (d+1) n (0,1,0) (2,2,0) RearSpace := by
  have m (z : d+1+1 < n-2) :=
    arch_arc (-1) 1 (-1) 2 0 (a := d+1+1) (b := n-2-1) (by omega) (by omega) (by decide)
  have v := (Arc.one (d+1) (0,1,0)).via (last_three_arc (by omega : 2 ≤ n)) (by omega)
    m (by decide) (by decide) (by decide)
    (by intro q a b; rw [a] at b; revert b; unfold Columns; decide)
    (by intro q a b; rw [a] at b; revert b; decide)
    (by intro q a b; rcases b with rfl|rfl|rfl <;> simp [Columns,diag,X,Y] at a)
  apply v.region
  intro q g
  rcases g with a|b|r
  · exact .inr (.inl a)
  · left; unfold Columns at b; omega
  exact .inr (.inr r)

end CubicHP.Ratio.Slide.Board
