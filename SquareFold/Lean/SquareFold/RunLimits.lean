module

public import SquareFold.RunFlags

/-! Infer lower bounds on sites with two backbone neighbors by
solving the two linear inequalities for I at fixed q. -/
@[expose] public section
namespace SquareFold.Middle

def lowerI (q B e : ℤ) :=
  let d := 3*q-20
  (-((4*(B-q^2-q)-d*q)/(2*d+4*e)))

def firstI (q J : ℤ) :=
  if 7 ≤ q then max 0 (lowerI q (24*q-3*J) 0) else 0

def several (m W J q : ℤ) := 7 ≤ q ∧ W ≤ m-2*q+firstI q J

instance (m W J q : ℤ) : Decidable (several m W J q) := by unfold several; infer_instance

def forcedI (m W J q : ℤ) :=
  let B := 16*q-2*J
  if several m W J q then
    max (firstI q J) (max ((q^2+q-B+1)/2) (lowerI q B 2))
  else firstI q J

def remaining (m W J q : ℤ) :=
  let I := forcedI m W J q
  let R := 24*q-3*J-6*I
  if several m W J q then min R (16*q-2*J-4*I) else R

namespace RunBudget

variable {m W J q I G : ℤ} (h : RunBudget m W J q I G)
include h

theorem q_cap : q ≤ surplusCap J / 2 := by
  by_cases big : 7 ≤ q
  · have sqr : (2*q-23)^2 ≤ 529-12*J := by linarith only [h.linear big,h.ordinary]
    have := lower_root sqr
    unfold surplusCap
    omega
  unfold surplusCap root
  omega

theorem lower {B e : ℤ} (big : 7 ≤ q) (pos : 0 ≤ e)
    (price : 2*G+6*I ≤ B+e*I) : lowerI q B e ≤ I := by
  unfold lowerI
  dsimp only
  rw [Int.neg_le_iff,Int.le_ediv_iff_mul_le (by omega)]
  linarith only [price,h.mixed big]

theorem first : firstI q J ≤ I := by
  unfold firstI
  split
  · exact max_le h.low (h.lower ‹_› (by decide) (by simpa using h.ordinary))
  exact h.low

theorem many (a : Middle.several m W J q) : 2*G+4*I ≤ 16*q-2*J :=
  h.several (by have := h.first; have := a.2; omega)

theorem forced : forcedI m W J q ≤ I := by
  unfold forcedI
  dsimp only
  split
  · rename_i a
    have b := h.many a
    exact max_le h.first (max_le (by have := h.linear a.1; omega)
      (h.lower a.1 (by decide) (by omega)))
  exact h.first

theorem remains : 2*G ≤ remaining m W J q := by
  have := h.forced
  have := h.ordinary
  unfold remaining
  dsimp only
  split
  · rename_i a
    have := h.many a
    omega
  omega

end RunBudget
end SquareFold.Middle
