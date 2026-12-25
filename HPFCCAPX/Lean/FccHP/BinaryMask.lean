module

public import FccHP.OutputCount

/-! Columns are binary-mask monomials of the indicated integer
weight. All products have at most k factors. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}

def mask {R : Type} [Monoid R] : (k : ℕ) → (Fin k → R) → ℕ → R
  | 0, _, _ => 1
  | k+1, v, j => (if j%2 = 0 then 1 else v 0) * mask k (fun i => v i.succ) (j/2)

theorem map_mask {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : Fin k → R) (j : ℕ) :
    φ (mask k v j) = mask k (fun i => φ (v i)) j := by
  induction k generalizing j with
  | zero => simp [mask]
  | succ k ih => simp only [mask,map_mul,apply_ite φ,map_one,ih]

theorem mask_degree (v : Fin k → K[X]) (low : ∀ i, (v i).natDegree ≤ d) (j : ℕ) :
    (mask k v j).natDegree ≤ k*d := by
  induction k generalizing j with
  | zero => simp [mask]
  | succ k ih =>
    rw [mask,Nat.succ_mul,Nat.add_comm (k*d)]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_
      (ih (fun i => v i.succ) (fun _ => low _) _))
    split
    · simp
    exact low _

theorem mask_power (x : E) (j : ℕ) (bound : j < 2^k) :
    mask k (fun i => x^(2^i.val)) j = x^j := by
  induction k generalizing x j with
  | zero =>
    rw [show j = 0 by simpa using bound,mask,pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at bound
    have rest := ih (x^2) (j/2) (by omega)
    have shift : (fun i : Fin k => x^(2^i.succ.val)) =
        (fun i : Fin k => (x^2)^(2^i.val)) := by
      funext i
      rw [Fin.val_succ,pow_succ',← pow_mul]
    rw [mask,shift,rest,← pow_mul]
    simp only [Fin.val_zero,pow_zero,pow_one]
    split
    · rw [one_mul,show 2*(j/2) = j by omega]
    · rw [← pow_succ',show 2*(j/2)+1 = j by omega]

end FccHP.Coding
