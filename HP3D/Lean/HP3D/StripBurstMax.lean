module

public import HP3D.StripBurstHigh

/-! Selecting the larger fee independently in each field, including equal fees. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def mask (k n x y : ℕ) :=
  let z := high k n x y
  z - (z >>> k)

def maximum (k n x y : ℕ) :=
  y ^^^ ((y ^^^ x) &&& mask k n x y)

variable {k n i x y : ℕ}

theorem masks (a : Safe k n x) (b : Safe k n y) (h : i<n) :
    digit k (mask k n x y) i = (bias k - 1)*winner k x y i := by
  have e : mask k n x y = Wide.pack k (fun j => (bias k - 1)*winner k x y j) n := by
    unfold mask
    simp only [highs a b,Nat.shiftRight_eq_div_pow]
    rw [show 2^k = bias k from rfl,Nat.mul_div_cancel_left _ (small k).1,
      pack_scale,Nat.sub_mul,one_mul]
  have m (j : ℕ) (_ : j<n) : (bias k-1) * winner k x y j < Wide.base k := by
    have := small k
    unfold winner
    split <;> simp only [mul_one,mul_zero] <;> omega
  rw [e]
  exact (Wide.fits (f:=fun j => (bias k-1)*winner k x y j) m).2 i h

theorem maxima (a : Safe k n x) (b : Safe k n y) (h : i<n) :
    digit k (maximum k n x y) i = max (digit k x i) (digit k y i) := by
  rw [maximum,digit_xor,digit_and,digit_xor,masks a b h,winner]
  split
  · rename_i p
    rw [max_eq_left p,mul_one,bias,
      Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (b.2 i h) (a.2 i h)),
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rename_i p
    simp [max_eq_right (Nat.le_of_not_le p)]

theorem maximum_safe (a : Safe k n x) (b : Safe k n y) : Safe k n (maximum k n x y) := by
  constructor
  · have l := a.1
    have r := b.1
    rw [Wide.base,← pow_mul] at l r ⊢
    exact Nat.xor_lt_two_pow r (Nat.and_le_left.trans_lt (Nat.xor_lt_two_pow r l))
  intro j h
  rw [maxima a b h]
  exact max_lt (a.2 j h) (b.2 j h)

theorem covered (a : Safe k n x) (b : Safe k n y) (check : high k n x y = Wide.marker k n)
    (h : i<n) : digit k y i ≤ digit k x i := by
  apply (happens a b h).mp
  have l : (high k n x y).testBit (k+(k+1)*i) = true := by rw [check];exact Wide.marked h
  simpa only [high,Nat.testBit_and,Wide.marked h,Bool.and_true] using l

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
