module

public import FccHP.PVCount
public import Mathlib.RingTheory.AdjoinRoot
public import FccHP.CodedPacking

/-! The actual columns of the binary-exponent generator. Each
new representative is a single squaring and monic remainder. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}
variable {u : ℕ} {P : K[X]}

noncomputable def input (K : Type) [Field K] (x : Seven.Bits u) : K[X] :=
  coefficients (fun j => if x j then 1 else 0)

theorem input_inj : Function.Injective (input (u := u) K) := by
  intro x y eq
  funext i
  have same := congrArg (fun p : K[X] => p.coeff i.val) eq
  simp only [input,read_coefficient] at same
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at same ⊢

theorem distinct_residues (monic : P.Monic) (deg : P.natDegree = u) (pos : 0 < u) :
    Function.Injective (fun x : Seven.Bits u => AdjoinRoot.mk P (input K x)) := by
  intro x y eq
  apply input_inj (K := K)
  by_contra ne
  have less (v : Seven.Bits u) : (input K v).natDegree < P.natDegree :=
    (small_degree _).trans_lt (by omega)
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt monic (sub_ne_zero.mpr ne)
    ((natDegree_sub_le _ _).trans_lt (max_lt (less x) (less y)))
  rw [map_sub]
  exact sub_eq_zero.mpr eq

noncomputable def powerRep (P : K[X]) (x : Seven.Bits u) : ℕ → K[X]
  | 0 => input K x
  | j+1 => ((powerRep P x j)^2) %ₘ P

theorem powerRep_mod (monic : P.Monic) (x : Seven.Bits u) (j : ℕ) :
    AdjoinRoot.mk P (powerRep P x j) = (AdjoinRoot.mk P (input K x))^(2^j) := by
  induction j with
  | zero => simp [powerRep]
  | succ j ih =>
    rw [powerRep,← AdjoinRoot.modByMonicHom_mk monic,AdjoinRoot.mk_leftInverse monic,
      map_pow,ih,pow_succ 2 j,pow_mul]

theorem powerRep_bound (monic : P.Monic) (deg : P.natDegree = u) (pos : 0 < u)
    (x : Seven.Bits u) (j : ℕ) : (powerRep P x j).natDegree ≤ u-1 := by
  cases j with
  | zero => exact small_degree _
  | succ j =>
    have ne : P ≠ 1 := by rintro rfl; simp at deg; omega
    have h := natDegree_modByMonic_lt ((powerRep P x j)^2) monic ne
    rw [powerRep]
    omega

end FccHP.Coding
