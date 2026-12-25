module
public import TriAPX.LineText

/-! Indices 0,1,2 stand for A,B,P-star. Measure both row paths
from the axis of the left leg to the last right socket. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable (d : Fin 3) (k : ℕ)

def base := 64+8*d.val

def line : Strip.Line where
  label i := base d+i%8+1
  gap _ := 10
  positive _ := by omega
  space _ := by decide

def c := (line d).x k
def w := c d k+10
def text := (line d).text k

theorem limits (i : ℕ) : 64 < (line d).label i ∧ (line d).label i ≤ 88 := by
  simp only [line,base]
  omega

theorem dimensions :
    14*(k : ℤ) ≤ c d k ∧ c d k ≤ 190*(k : ℤ) ∧
    (line d).time k = 2*c d k-10*(k : ℤ) := by
  unfold c
  induction k with
  | zero => simp [Strip.Line.x,Strip.Line.time]
  | succ i h =>
    have g := limits d i
    rw [Strip.Line.x,Strip.Line.time,Strip.Line.width,Strip.steps,Nat.cast_succ]
    have : (line d).gap i = 10 := rfl
    omega

theorem budget : w d k < spanBudget k 35600 ∧ ((text d k).s : ℤ) < spanBudget k 35600 := by
  have := dimensions d k
  unfold text w spanBudget
  rw [Strip.Line.size]
  omega

variable {k} (S : GuardScale k)

theorem socket : 0 < c d k ∧ c d k ≤ S.K := by
  have := dimensions d k
  have := S.live
  unfold GuardScale.K spanBudget
  omega

def row (top : Bool) :=
  ((line d).row top (!top) k).shift (0,S.K-1)

theorem ends :
    (row d S true).start = (0,S.K) ∧ (row d S true).finish = (c d k,S.K) ∧
    (row d S false).start = (c d k,S.K-1) ∧ (row d S false).finish = (0,S.K-1) := by
  have e (b : Bool) : (row d S b).start = ((line d).row b (!b) k).start+(0,S.K-1) ∧
      (row d S b).finish = ((line d).row b (!b) k).finish+(0,S.K-1) := ⟨rfl,rfl⟩
  rw [(e true).1,(e true).2,(e false).1,(e false).2]
  simp [Strip.Line.row,Route.facing,Route.reverse_start,Route.reverse_finish,
    Strip.Line.Partial.start,Strip.Line.Partial.finish,c,Strip.Line.height]

theorem sites {z : Site} {top : Bool} (m : (row d S top).visits z) :
    0 ≤ z.1 ∧ z.1 ≤ c d k ∧
    (if top then S.K ≤ z.2 ∧ z.2 ≤ S.K+1 else S.K-2 ≤ z.2 ∧ z.2 ≤ S.K-1) ∧
    (z.1 = 0 → z.2 = if top then S.K else S.K-1) ∧
    (top = false → z.1 = c d k → z.2 = S.K-1) := by
  rw [row,Route.shifted] at m
  have := (line d).row_sites top (!top) k m
  cases top <;> simp [Strip.Line.height,Strip.Line.band,c] at * <;> omega

theorem separate {z : Site} (u : (row d S true).visits z) (v : (row d S false).visits z) :
    False := by
  have := sites d S u
  have := sites d S v
  simp only [ite_true,Bool.false_eq_true,ite_false] at *
  omega

end TriAPX.Patch
