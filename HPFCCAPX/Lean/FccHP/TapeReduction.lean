module

public import FccHP.TapeCoefficients

/-! For each Horner step subtract the high coefficient times a monic modulus, then keep the low n entries. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

def trim (n : ℕ) (b a : List K) := (sum a (scale (-a[n]?.getD 0) b)).take n

def reduce (n : ℕ) (b : List K) : List K → List K
  | [] => []
  | x::xs => trim n b (x :: reduce n b xs)

theorem reduced_size (n : ℕ) (b a : List K) : (reduce n b a).length ≤ n := by
  cases a <;> simp [reduce,trim]

variable {P : K[X]}

theorem trim_eq (h : a.length ≤ n+1) (hb : poly b = P) (m : P.Monic) (d : P.natDegree = n) :
    poly (trim n b a) = poly a + C (-a[n]?.getD 0)*P := by
  have e := m.coeff_natDegree
  rw [d] at e
  rw [trim,trunc,poly_sum,poly_scale,hb]
  intro j ge
  rw [poly_sum,poly_scale,hb,coeff_add,coeff_C_mul]
  rcases ge.eq_or_lt with rfl|lt
  · simp [e,coeff]
  rw [zero_at (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem same (hb : poly b = P) (m : P.Monic) (d : P.natDegree = n) (a : List K) :
    AdjoinRoot.mk P (poly (reduce n b a)) = AdjoinRoot.mk P (poly a) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have e : (x :: reduce n b xs).length ≤ n+1 := Nat.succ_le_succ (reduced_size _ _ _)
    rw [reduce,trim_eq e hb m d,poly,poly]
    simp only [map_add,map_mul,AdjoinRoot.mk_self,ih,mul_zero,add_zero]
end FccHP.Tape
