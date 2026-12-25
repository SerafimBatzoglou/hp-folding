module
public import TriAPX.ValueGap

/-! Integral geometric weights for the transfer. The radix and the
target approximation denominator are independent of clause counts. -/
@[expose] public section
namespace TriAPX
open Finset

structure Weights where
  t : ℕ
  loss : ℕ
  cost : ℕ
  cap : ℕ

namespace Weights
variable (W : Weights)

def radix := 4*W.loss*W.cost*W.t+2
def weight (i : Fin W.t) := W.radix^(W.t-1-i.val)
def denom := 4*W.loss*W.cap*W.t*W.radix^W.t+1

theorem base : 2 ≤ W.radix := by unfold radix; omega

theorem positive (i : Fin W.t) : 0 < W.weight i :=
  Nat.pow_pos (by have := W.base; omega)

theorem drop {i j : Fin W.t} (lt : i < j) :
    W.radix*W.weight j ≤ W.weight i := by
  unfold weight
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by have := W.base; omega) (by omega)

def size (unit : ℕ) (j : Fin W.t) := W.weight j*unit
def total (unit : ℕ) := ∑ i, W.size unit i
def after (unit : ℕ) (j : Fin W.t) := ∑ i ∈ univ.filter (j < ·), W.size unit i

theorem atLeast (unit : ℕ) (i : Fin W.t) : unit ≤ W.size unit i :=
  Nat.le_mul_of_pos_left _ (W.positive i)

theorem totalBound (unit : ℕ) : W.total unit ≤ W.t*W.radix^W.t*unit := by
  have u : ∀ i : Fin W.t, W.size unit i ≤ W.radix^W.t*unit := fun i =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := W.base; omega)
      (Nat.sub_le _ _ |>.trans (Nat.sub_le W.t 1)))
  calc
    _ ≤ ∑ _ : Fin W.t, W.radix^W.t*unit := sum_le_sum (fun i _ => u i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem tailBound (unit : ℕ) (j : Fin W.t) :
    4*W.loss*(W.cost*W.after unit j) ≤ W.size unit j := by
  let s := (univ : Finset (Fin W.t)).filter (j < ·)
  have b : 4*W.loss*W.cost*W.t ≤ W.radix := by unfold radix; omega
  have u : ∀ i ∈ s, 4*W.loss*W.cost*W.t*W.size unit i ≤ W.size unit j := by
    intro i m
    have g := (Nat.mul_le_mul_right (W.weight i) b).trans (W.drop (mem_filter.mp m).2)
    rw [size,←mul_assoc]
    exact Nat.mul_le_mul_right _ g
  apply Nat.le_of_mul_le_mul_left _ ((Nat.zero_le _).trans_lt j.isLt)
  calc
    _ = ∑ i ∈ s, 4*W.loss*W.cost*W.t*W.size unit i := by
      rw [←mul_sum]; unfold after; dsimp only [s]; ring
    _ ≤ ∑ _ ∈ s, W.size unit j := sum_le_sum u
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)

end Weights
end TriAPX

namespace TriAPX.Weights
variable (W : Weights) {unit : ℕ} (j : Fin W.t)

theorem scale {U : ℕ} (h : U ≤ W.cap*W.total unit) :
    4*W.loss*U ≤ W.denom*W.size unit j := by
  have u := h.trans (Nat.mul_le_mul_left W.cap (W.totalBound unit))
  calc
    _ ≤ 4*W.loss*(W.cap*(W.t*W.radix^W.t*unit)) := Nat.mul_le_mul_left _ u
    _ = 4*W.loss*W.cap*W.t*W.radix^W.t*unit := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (W.atLeast unit j)

theorem smallLoss {U S : ℕ} (g : 0 < unit) (upper : U ≤ W.cap*W.total unit)
    (near : W.denom*(U-S) ≤ W.denom*(W.cost*W.after unit j)+U) :
    W.loss*(U-S) < W.size unit j := by
  have pos : 0 < W.denom := Nat.zero_lt_succ _
  have nz := Nat.mul_pos pos (g.trans_le (W.atLeast unit j))
  have h : 4*(W.denom*(W.loss*(U-S))) ≤ W.denom*W.size unit j + W.denom*W.size unit j := by
    calc
      _ = 4*W.loss*(W.denom*(U-S)) := by ring
      _ ≤ 4*W.loss*(W.denom*(W.cost*W.after unit j)+U) := Nat.mul_le_mul_left _ near
      _ = W.denom*(4*W.loss*(W.cost*W.after unit j))+4*W.loss*U := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (W.tailBound unit j)) (W.scale j upper)
  exact lt_of_mul_lt_mul_left' (show W.denom*(W.loss*(U-S)) < W.denom*W.size unit j by omega)

theorem fromFold {w : Word} (g : 0 < unit) (upper : ceiling w ≤ W.cap*W.total unit)
    (iso : Isolated w) (wit f : Fold w)
    (sat : ceiling w ≤ wit.score+W.cost*W.after unit j) (near : Approx f 1 W.denom) :
    W.loss*(ceiling w-f.score) < W.size unit j := by
  apply W.smallLoss j g upper
  have a := Nat.mul_le_mul_left W.denom sat
  have b := (Nat.mul_le_mul_left W.denom wit.le_optimum).trans near.2
  have c := f.score_le_ceiling iso
  rw [Nat.mul_add] at a
  rw [Nat.add_mul,Nat.one_mul] at b
  rw [Nat.mul_sub]
  omega

end TriAPX.Weights
