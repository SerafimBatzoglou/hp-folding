module

public import FccHP.TapeReduction

/-! Compute the sequence of reduced Frobenius powers with a bounded coefficient list at each step. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

def reps (b : List K) (v : Seven.Bits n) : ℕ → List K
  | 0 => List.ofFn (fun i => if v i then 1 else 0)
  | j+1 =>
    let s := reps b v j
    reduce n b (product s s)

theorem size (b : List K) (v : Seven.Bits n) (j : ℕ) :
    (reps b v j).length ≤ n := by
  cases j with
  | zero => simp [reps]
  | succ _ => exact reduced_size _ _ _

theorem bounded (p : 0 < n) (h : a.length ≤ n) : (poly a).natDegree < n := by
  by_contra! e
  have ne : poly a ≠ 0 := by rintro z; rw [z,natDegree_zero] at e; omega
  exact (leadingCoeff_ne_zero.mpr ne) (zero_at (h.trans e))

variable {P : K[X]}

theorem reps_eq (hb : poly b = P) (m : P.Monic) (d : P.natDegree = n) (p : 0 < n)
    (v : Seven.Bits n) (j : ℕ) : poly (reps b v j) = powerRep P v j := by
  induction j with
  | zero => exact input _
  | succ j ih =>
    by_contra ne
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt m (sub_ne_zero.mpr ne)
    case a => rw [map_sub,sub_eq_zero,powerRep_mod m,reps,same hb m d,poly_mul,ih,map_mul,
        powerRep_mod m,pow_succ,pow_mul,sq]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have e := powerRep_bound m d p v (j+1)
    rw [d]
    exact max_lt (bounded p (size b v _)) (by omega)
end FccHP.Tape
