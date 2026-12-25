module

public import HP3D.SixEarns

/-! Widths, heights and consumption of an arbitrary active choice. Cuts will form one suffix. Keep the first surplus H in the last post. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


structure Valid (w : Choice) (k m : ℕ) : Prop where
  depth : 3 ≤ k
  wide : 2 ≤ w.n
  cut : w.q ≤ w.n
  holes : w.e + (if w.q=0 then 0 else 1) ≤ k
  equal : 0 < w.e → w.q=0 ∨ w.q=w.n
  pair : 0 < w.e → w.n≠3
  rise : w.a+2 ≤ w.n
  bit : w.c ≤ 1
  alone : 0 < w.a+w.c → w.q=0 ∧ w.e=0
  use : w.n*k+w.a+w.c ≤ m+w.q+w.e
  exactSize : w.c=0 → w.n*k+w.a=m+w.q+w.e

variable {k m n q : ℕ} {w : Choice}

theorem valid (p : 3 ≤ k) (h : w ∈ options k m) : Valid w k m := by
  obtain ⟨n,_,y⟩ := List.mem_flatMap.mp h
  obtain ⟨q,r,a⟩ := List.mem_filterMap.mp y
  simp only [attempt] at a
  by_cases g : (decide (n < 2) || decide (k < n*k-m-q + (if q=0 then 0 else 1)) ||
        (decide (0 < n*k-m-q) && n == 3)) = true
  · rw [ite_eq_left g] at a; contradiction
  rw [ite_eq_right g] at a
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
    not_or,not_lt] at g
  cases a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  have z : q ≤ n ∧ q ≤ n*k-m := by rcases r with rfl|rfl <;> omega
  clear h y
  constructor <;> (try dsimp) <;> split_ifs at * <;> (try omega)
  exact False.elim

namespace Choice

def high (w : Choice) (k i : ℕ) :=
  if w.n ≤ i+w.q then k-1 else
    if (0 < i ∧ i ≤ w.a) ∨ (i+1=w.n ∧ w.c=1) then k+1 else k

def low (w : Choice) (i : ℕ) :=
  if i+2=w.n then (w.e+1)/2 else if i+1=w.n then w.e/2 else 0

def used (w : Choice) (k : ℕ) := w.n*k+w.a+w.c-w.q-w.e

end Choice

namespace Valid

variable (h : Valid w k m)
include h

theorem bounds (i : ℕ) (hi : i < w.n) :
    k-1 ≤ w.high k i ∧ w.high k i ≤ k+1 ∧ w.low i < w.high k i := by
  have := h.depth
  have := h.holes
  unfold Choice.high Choice.low
  split_ifs at * <;> omega

theorem consume : w.n ≤ w.used k ∧ w.used k ≤ m ∧ (w.c=0 → w.used k=m) := by
  have := h.wide
  have := h.cut
  have := h.holes
  have := h.use
  have := h.exactSize
  have g := Nat.mul_le_mul_right (w.n-1) h.depth
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm k] at g
  have := h.depth
  unfold Choice.used
  split_ifs at * <;> omega

end Valid

end HP3D.Profile.Runs.Depth
