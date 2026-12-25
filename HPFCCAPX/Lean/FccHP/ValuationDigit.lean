module

public import FccHP.ValuationPreserve
public import FccHP.ThresholdOrder

/-! A comparison against the low i bits, with the next higher bit taking precedence. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

def low (v : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => low v i + if v i then 2^i else 0

theorem range (v : ℕ → Bool) (i : ℕ) : low v i < 2^i := by
  induction i with
  | zero => simp [low]
  | succ i ih =>
    rw [low,pow_succ]
    split <;> omega

def bit (z i : ℕ) := decide (2^i ≤ z % 2^(i+1))

theorem residue (z i : ℕ) :
    z % 2^(i+1) = z % 2^i + if bit z i then 2^i else 0 := by
  let q := 2^i
  let r := z % 2^(i+1)
  have pos : 0 < q := by unfold q; positivity
  have h : r < q*2 := by rw [← show 2^(i+1) = q*2 from pow_succ 2 i]; exact Nat.mod_lt _ (by positivity)
  have e : z % 2^i = r % q := by
    unfold r q
    rw [pow_succ,Nat.mod_mul_right_mod]
  simp only [e,bit,decide_eq_true_eq]
  change r = r % q + if q ≤ r then q else 0
  split
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ r),Nat.mod_eq_of_lt (by omega : r-q < q)]
    omega
  rw [Nat.mod_eq_of_lt (by omega : r < q),add_zero]

def test (d : Mode) (fixed carry input : Bool) : Bool :=
  if fixed = input then carry else
    match d with
    | .maximize => input
    | .minimize => fixed

theorem test_ok (d : Mode) (v : ℕ → Bool) (z i : ℕ) :
    test d (bit z i) (decide (d.dominates (low v i) (z % 2^i))) (v i) =
    decide (d.dominates (low v (i+1)) (z % 2^(i+1))) := by
  have x := range v i
  have y := Nat.mod_lt z (show 0 < 2^i by positivity)
  rw [low,residue]
  cases d <;> cases bit z i <;> cases v i <;> simp [test,Mode.dominates] <;> omega
end FccHP.Valuation
