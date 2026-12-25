module

public import FccHP.EvaluateObjective

/-! The prefix value low has exactly the supplied little-endian digits. Relate the comparator's remainder test to a quotient modulo two. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem radix (v : ℕ → Bool) (k : ℕ) :
    low v (k+1) = low v k + 2^k*(v k).toNat := by
  rw [low]
  cases v k <;> simp

theorem reduce (v : ℕ → Bool) (h : K ≤ M) :
    low v M % 2^K = low v K := by
  induction h with
  | refl => exact Nat.mod_eq_of_lt (Valuation.range _ _)
  | @step m h ih =>
    rw [radix]
    obtain ⟨u,e⟩ := pow_dvd_pow (2 : ℕ) h
    rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left,ih]

theorem digit (v : ℕ → Bool) (h : K < M) :
    low v M / 2^K % 2 = (v K).toNat := by
  rw [← Nat.mod_mul_right_div_self,← pow_succ,reduce v h,radix,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (Valuation.range _ _),zero_add]

theorem higher (v : ℕ → Bool) (h : K < M) :
    low v M / 2^K = (v K).toNat + 2*(low v M / 2^(K+1)) := by
  rw [← digit v h,pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem bit (z k : ℕ) : (Valuation.bit z k).toNat = (z / 2^k)%2 := by
  have b := Nat.mod_lt (z / 2^k) (by decide : 0 < 2)
  rw [Valuation.bit,pow_succ]
  have w := Nat.mod_mul_right_div_self z (2^k) 2
  have e := (Nat.div_lt_iff_lt_mul (x := z % (2^k*2)) (y := 1)
    (show 0 < 2^k by positivity))
  rw [one_mul,w] at e
  by_cases h : 2^k ≤ z%(2^k*2)
  · rw [decide_eq_true h]; simp; omega
  rw [decide_eq_false h]
  simp
  omega

end FccHP.Scale
