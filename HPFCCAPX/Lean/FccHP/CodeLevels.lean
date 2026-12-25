module

public import FccHP.CodeRadius

/-! Level zero is the emitted packet. Level i+1 expands into
q(r_i) consecutive symbols of level i, with r_0 = r. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

def rate (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => (rate r i)^2

def width (r i : ℕ) := (rate r i)^4
def arity (r i : ℕ) := 2^(2*rate r i)

def packets (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => arity r i * packets r i

def scale (r : ℕ) : ℕ → ℕ
  | 0 => 2*radius (r^4)
  | i+1 => 2^(5*rate r i)

theorem width_succ (r i : ℕ) : width r (i+1) = (rate r i)^8 := by
  rw [width,rate,← Nat.pow_mul]

theorem packets_pos (r i : ℕ) : 0 < packets r i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ih

namespace Large
variable (big : Large r)
include big

theorem at_level (i : ℕ) : Large (rate r i) := by
  induction i with
  | zero => exact big
  | succ i ih => exact ih.square

theorem rising (i : ℕ) : r ≤ rate r i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [rate]
    have := (big.at_level i).grows
    omega

theorem extent (i : ℕ) : packets r (i+1) ≤ 2^(3*rate r i) := by
  induction i with
  | zero =>
    rw [packets,packets,arity,Nat.mul_one]
    exact two_mono (by omega)
  | succ i ih =>
    rw [packets,arity]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [← Nat.pow_add]
    apply two_mono
    rw [rate,pow_two]
    have lo := (big.at_level i).lower
    have := Nat.mul_le_mul_right (rate r i) (show 3 ≤ rate r i by omega)
    omega

theorem margin (i : ℕ) : 4*scale r i ≤ 2^(4*rate r i) := by
  cases i with
  | zero =>
    rw [scale,rate]
    have h := two_mono (show r+1 ≤ 4*r by have := big.lower; omega)
    rw [Nat.pow_succ] at h
    have := big.radius_bound
    omega
  | succ i =>
    rw [scale,rate,show 4 * 2^(5*rate r i) = 2^(2+5*rate r i) by rw [Nat.pow_add]]
    apply two_mono
    have := (big.at_level i).grows
    have := (big.at_level i).lower
    omega

theorem inclusion (i : ℕ) :
    4*scale r i + 2*(radius (r^4)*packets r (i+1)) ≤ scale r (i+1) :=
  (big.at_level i).parent_scale (big.radius_bound.trans (two_mono (big.rising i)))
    (big.margin i) (big.extent i)

end Large
end FccHP.Coding
