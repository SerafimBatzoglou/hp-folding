module

public import HP3D.CompactAdjustedGoal

/-! Packed potentials with one unsigned entry for each of several independent inequalities. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

theorem unpack (k x n : ℕ) : pack k (digit k x) n = x % base k^n := by
  induction n with
  | zero => rw [pack,pow_zero,Nat.mod_one]
  | succ n ih =>
    rw [pack_succ,ih,digit_div,pow_succ]
    have h := Nat.mod_add_div x (base k ^ n)
    have j := Nat.mod_add_div (x / base k ^ n) (base k)
    have e : x = x % base k ^ n + base k ^ n * (x / base k ^ n % base k) +
        base k ^ n * base k * (x / base k ^ n / base k) := by
      rw [add_assoc,mul_assoc (base k ^ n) (base k),← mul_add,j,h]
    have a := Nat.mod_lt x (show 0 < base k ^ n by have := pos k; positivity)
    have b := Nat.mod_lt (x / base k ^ n) (pos k)
    have c := Nat.mul_le_mul_left (base k ^ n) b
    rw [Nat.mul_succ] at c
    conv => rhs; lhs; rw [e]
    rw [Nat.add_mul_mod_self_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm

def limit (k : ℕ) := 2^(k-2)-1

def masked (k n x : ℕ) := x &&& pack k (fun _ => limit k) n

def potential (k n x : ℕ) : Block := ⟨masked k n x,limit k⟩

def entry (k n x i : ℕ) : ℤ := digit k (masked k n x) i

theorem valid (k n x : ℕ) : Represents k n (potential k n x) (entry k n x) := by
  have lt : limit k < base k := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k-2 ≤ k+1 by omega)
    have j := pos k
    unfold limit base at *
    omega
  obtain ⟨h,d⟩ := fits (k:=k) (n:=n) (f:=fun _ => limit k) (fun _ _ => lt)
  have b : masked k n x < base k ^ n := lt_of_le_of_lt Nat.and_le_right h
  constructor
  · change (masked k n x : ℤ) = Wide.encode k n (fun i => ↑(digit k (masked k n x) i))
    rw [← pack_eq,unpack,Nat.mod_eq_of_lt b]
  intro i hi
  simp only [potential,entry,abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le]
  rw [masked,digit,Nat.shiftRight_and_distrib,base,Nat.and_mod_two_pow]
  exact Nat.and_le_right.trans (d i hi).le

end Vector

end
end HP3D.Profile.Compact
