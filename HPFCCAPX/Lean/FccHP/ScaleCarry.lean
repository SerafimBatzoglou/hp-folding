module

public import FccHP.ScaleBits

/-! A carry moving upward through the low digits and a remainder moving downward through the high digits suffice for fixed rational scaling. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

def carry (a c : ℕ) (v : ℕ → Bool) (k : ℕ) := (a*low v k+c)/2^k

def upper (b : ℕ) (v : ℕ → Bool) (m l : ℕ) := low v m / 2^(m-l) % (b*2)

def scaled (a b c : ℕ) (v : ℕ → Bool) (m : ℕ) := (a*low v m+c)/b

theorem first (a c : ℕ) (v : ℕ → Bool) : carry a c v 0 = c := by simp [carry,low]

theorem up (a c : ℕ) (v : ℕ → Bool) (k : ℕ) :
    carry a c v (k+1) = (carry a c v k+a*(v k).toNat)/2 := by
  simp only [carry,pow_succ,radix]
  rw [show a*(low v k + 2^k*(v k).toNat)+c =
      (a*low v k+c)+2^k*(a*(v k).toNat) by ring,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity)]

theorem bound (a c : ℕ) (v : ℕ → Bool) (k : ℕ) : carry a c v k ≤ a+c := by
  induction k with
  | zero => rw [first]; omega
  | succ k ih => rw [up]; cases v k <;> simp <;> omega

theorem begin (b : ℕ) (v : ℕ → Bool) (m : ℕ) : upper b v m 0 = 0 := by
  rw [upper,Nat.sub_zero,Nat.div_eq_of_lt (Valuation.range _ _),Nat.zero_mod]

theorem down (b : ℕ) (v : ℕ → Bool) (h : K < M) :
    upper b v M (K+1) = ((v (M-(K+1))).toNat + 2*upper b v M K) % (b*2) := by
  have z : M-(K+1) < M := by omega
  unfold upper
  rw [higher v z,show M-(K+1)+1 = M-K by omega]
  rw [Nat.add_mod,Nat.add_mod (v _).toNat (2*(_ % _)),Nat.mul_mod_mod]

end FccHP.Scale
