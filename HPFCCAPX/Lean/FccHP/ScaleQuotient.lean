module

public import FccHP.ScaleCarry

/-! Exact low bits and overflow for a scaled value, including the carry used to round up. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem split (a c : ℕ) (v : ℕ → Bool) (h : K ≤ M) :
    (a*low v M+c)/2^K = carry a c v K + a*(low v M / 2^K) := by
  have z : low v K + 2^K*(low v M / 2^K) = low v M := by
    rw [← reduce v h,Nat.mod_add_div]
  have e : a*low v M+c = (a*low v K+c)+2^K*(a*(low v M / 2^K)) := by
    calc
      _ = a*(low v K + 2^K*(low v M / 2^K))+c := by rw [z]
      _ = _ := by ring
  rw [e,Nat.add_mul_div_left _ _ (by positivity)]
  rfl

theorem bit_eq (a b c : ℕ) (v : ℕ → Bool) (h : K ≤ M) :
    (Valuation.bit (scaled a b c v M) K).toNat =
      ((carry a c v K+a*upper b v M (M-K)) % (b*2)) / b := by
  rw [bit,scaled,Nat.div_div_eq_div_mul,Nat.mul_comm b,← Nat.div_div_eq_div_mul,
    split a c v h,← Nat.mod_mul_right_div_self,upper,Nat.sub_sub_self h]
  congr 1
  rw [Nat.add_mod,Nat.add_mod (carry _ _ _ _) (a*(_ % _)),Nat.mul_mod_mod]

theorem fits (a c : ℕ) (v : ℕ → Bool) (m : ℕ) (h : 0 < B) :
    scaled a B c v m < 2^m ↔ carry a c v m < B := by
  rw [scaled,carry,Nat.div_lt_iff_lt_mul h,Nat.div_lt_iff_lt_mul (by positivity),
    Nat.mul_comm B]

end FccHP.Scale
