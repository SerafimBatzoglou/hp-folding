module

public import CubicHP.DoublePlace

/-! Strip times are absolute within their branch. Skip the first
primary. Reserve the last secondary only at the penultimate time. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave LocalPlan

abbrev Clock := ℕ → ℕ

def front (a : Clock) (i : ℕ) := a (i+1)

def skipV (d h : ℕ) (b : Clock) := if b (h+3)+1 = d then 0 else 1

def rear (d h : ℕ) (b : Clock) (i : ℕ) := b (i+skipV d h b)

structure Series (H : ℕ → Prop) (h : ℕ) (u v : Clock) : Prop where
  height : 4 ≤ h
  early : ∀ i ≤ h, u i % 2 = 0 ∧ H (u i)
  late : ∀ i ≤ h+2, v i % 2 = 1 ∧ H (v i)
  left : ∀ i j, i < j → j ≤ h → u i < u j
  right : ∀ i j, i < j → j ≤ h+2 → v i < v j
  sep : u h < v 0

def fee (h : ℕ) (u v : Clock) := if u h+1 = v 0 then 1 else 0

structure Prepared (H : ℕ → Prop) (d h : ℕ) (u v : Clock) : Prop where
  series : Series H h u v
  room : Margins (u 0) (v (h+2)) d
  start : H 0
  corner : u h+1 = v 0 → H (d-1)

variable {a b u v : Clock} {d h i j : ℕ} {H : ℕ → Prop}

theorem prepare (p : Samples H d (h+2) (h+4) a b) (l : 4 ≤ h) :
    Prepared H d h (front a) (rear d h b) := by
  have small : skipV d h b ≤ 1 := by unfold skipV; split <;> omega
  have early : 4 ≤ a 1 := by
    have := p.early 0 (by omega)
    have := p.early 1 (by omega)
    have := p.left 0 1 (by omega) (by omega)
    omega
  have endAt := p.late (h+3) (by omega)
  have last := p.late (h+2) (by omega)
  have := p.right (h+2) (h+3) (by omega) (by omega)
  have := p.parity
  have exit : rear d h b (h+2)+3 ≤ d := by
    unfold rear skipV
    split
    · change b (h+2)+3 ≤ d
      omega
    change b (h+3)+3 ≤ d
    omega
  have odd := (p.late (h+2+skipV d h b) (by omega)).2.1
  refine ⟨⟨l,?_,?_,?_,?_,?_⟩,⟨early,(p.early 1 (by omega)).2.1,exit,?_⟩,p.first,?_⟩
  · intro i t
    exact (p.early (i+1) (by omega)).2
  · intro i t
    exact (p.late (i+skipV d h b) (by omega)).2
  · intro i j t r
    exact p.left (i+1) (j+1) (by omega) (by omega)
  · intro i j t r
    exact p.right (i+skipV d h b) (j+skipV d h b) (by omega) (by omega)
  · exact p.cross (h+1) (by omega) (0+skipV d h b) (by omega)
  · unfold rear at *
    omega
  intro e
  by_cases c : b (h+3)+1 = d
  · rw [show d-1 = b (h+3) by omega]
    exact endAt.2.2
  have := (p.late 0 (by omega)).2.1
  have := (p.late 1 (by omega)).2.1
  have := p.cross (h+1) (by omega) 0 (by omega)
  have := p.right 0 1 (by omega) (by omega)
  rw [front,rear,skipV,ite_eq_right c,Nat.zero_add] at e
  omega

namespace Series
variable (r : Series H h u v)
include r

theorem du (l : i ≤ j) (b : j ≤ h) : u i + 2*(j-i) ≤ u j := by
  induction j, l using Nat.le_induction with
  | base => omega
  | succ j e ih =>
    have := ih (by omega)
    have := (r.early j (by omega)).1
    have := (r.early _ b).1
    have := r.left j _ (by omega) b
    omega

theorem dv (l : i ≤ j) (b : j ≤ h+2) : v i + 2*(j-i) ≤ v j := by
  induction j, l using Nat.le_induction with
  | base => omega
  | succ j e ih =>
    have := ih (by omega)
    have := (r.late j (by omega)).1
    have := (r.late _ b).1
    have := r.right j _ (by omega) b
    omega

theorem noncov (a : i ≤ h) (b : j ≤ h+2) (c : i < h ∨ 0 < j ∨ u h+1 ≠ v 0) :
    u i+1 < v j := by
  have := r.du a le_rfl
  have := r.dv (Nat.zero_le j) b
  have := r.sep
  omega

end Series
end CubicHP.Ratio.Double
