module

public import CubicHP.ImageCount

/-! Squarefree monomials in numerical binary mask order. A set bit
    selects one of the polynomials for the successive squares. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial

def mask {R : Type} [Monoid R] : (k : ℕ) → (Fin k → R) → ℕ → R
  | 0, _, _ => 1
  | k+1, v, j => (v 0)^(j%2) * mask k (fun i => v i.succ) (j/2)

theorem map_mask {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (v : Fin k → R) (j : ℕ) :
    φ (mask k v j) = mask k (fun i => φ (v i)) j := by
  induction k generalizing j with
  | zero => rw [mask,mask,map_one]
  | succ k ih => rw [mask,mask,map_mul,map_pow,ih]

theorem mask_powers {R : Type} [Monoid R] (k : ℕ) (v : Fin k → R) (x : R) (j : ℕ)
    (small : j < 2^k) (powers : ∀ i, v i = x ^ (2^i.val)) :
    mask k v j = x ^ j := by
  induction k generalizing x j with
  | zero =>
    have := show j = 0 by rw [Nat.pow_zero] at small; omega
    rw [mask,this,pow_zero]
  | succ k ih =>
    have half : j/2 < 2^k := by rw [Nat.pow_succ] at small; omega
    have tail (i : Fin k) : v i.succ = (x^2) ^ (2^i.val) := by
      rw [powers,← pow_mul,Fin.val_succ,Nat.pow_succ',Nat.mul_comm]
    rw [mask,ih _ (x^2) _ half tail,powers,Fin.val_zero,Nat.pow_zero,pow_one,← pow_mul,
      ← pow_add,Nat.mod_add_div]

theorem mask_degree {F : Type} [Field F] {d : ℕ} (k : ℕ) (v : Fin k → F[X]) (j : ℕ)
    (deg : ∀ i, (v i).natDegree ≤ d) :
    (mask k v j).natDegree ≤ k*d := by
  induction k generalizing j with
  | zero => simp [mask]
  | succ k ih =>
    rw [mask,Nat.succ_mul,Nat.add_comm (k*d) d]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (ih _ _ (fun i => deg i.succ)))
    have e : j%2 = 0 ∨ j%2 = 1 := by omega
    rcases e with e|e
    · simp [e]
    · rw [e,pow_one]
      exact deg 0

end CubicHP.Code
