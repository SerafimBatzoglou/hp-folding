module

public import CubicHP.Calibrate
import Mathlib.Tactic.Ring.Basic

/-! The last feasible component has x edges of each type in total.
    Its weight controls both the additive error and all later copies. -/
@[expose] public section
namespace CubicHP.Threshold

theorem squeeze {B C q R J g x j t : ℕ}
    (low : 8*q*C < R) (high : 8*q*C*R^J < B) (pos : 0 < x)
    (mass : g ≤ 4*R^J*x) (tail : R*j ≤ 4*x) (loss : B*t ≤ C*(g+B*j)) :
    q*t < x := by
  have small : 2*q*C*g < B*x := calc
    _ ≤ 2*q*C*(4*R^J*x) := Nat.mul_le_mul_left _ mass
    _ = 8*q*C*R^J*x := by ring
    _ < B*x := Nat.mul_lt_mul_of_pos_right high pos
  have later : 2*q*C*j ≤ x := by
    have le := (Nat.mul_le_mul_right j low.le).trans tail
    rw [show 8*q*C*j = 4*(2*q*C*j) by ring] at le
    omega
  have s := Nat.mul_le_mul_left (2*q) loss
  have z := Nat.mul_le_mul_left B later
  rw [show 2*q*(B*t) = 2*(B*(q*t)) by ring,
    show 2*q*(C*(g+B*j)) = 2*q*C*g + B*(2*q*C*j) by ring] at s
  by_contra! h
  have := Nat.mul_le_mul_left B h
  omega

open Code
variable {r q Δ J g : ℕ}
theorem Ready.extract (h : Ready q Δ J r) (G : Graph g) (γ : Family r)
    (expand : ImageBound γ) (size : 2^(2*r) ≤ g) (deg : G.degreeBound Δ)
    {x : ℕ} (pos : 0 < x) (mass : g ≤ 4*(r^100)^J*x)
    {p : Finset (EdgeTriple g)} (pack : G.Packing p) (tail : r^100*(g-p.card) ≤ 4*x)
    (f : Fold (G.codedWord γ)) {a : ℕ} (allow : a ≤ 2) (near : Approx f a (2^r)) :
    G.Packing (G.decodeWord γ h.big f) ∧ q*(g-(G.decodeWord γ h.big f).card) < x := by
  obtain ⟨ok,cmp⟩ := G.transfer γ h.big expand size deg f allow near
  exact ⟨ok,squeeze h.tail h.error pos mass tail (cmp p pack)⟩

end CubicHP.Threshold
