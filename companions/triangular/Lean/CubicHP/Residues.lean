module

public import CubicHP.PowerTable
public import Mathlib.RingTheory.AdjoinRoot

/-! Encode input bits as coefficients. Repeated squaring with a
    reduction after every step keeps all representatives short. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial
variable {F : Type} [Field F] {u : ℕ} {P : F[X]}

noncomputable def squareRep (P p : F[X]) : ℕ → F[X]
  | 0 => p
  | j+1 => (squareRep P p j)^2 %ₘ P

theorem squareRep_small (m : P.Monic) (size : P.natDegree = u)
    (p : F[X]) (small : p.natDegree < u) (j : ℕ) :
    (squareRep P p j).natDegree < u := by
  have ne : P ≠ 1 := by intro eq; rw [eq,natDegree_one] at size; omega
  cases j with
  | zero => exact small
  | succ j => exact (natDegree_modByMonic_lt _ m ne).trans_eq size

theorem squareRep_power (m : P.Monic) (p : F[X]) (j : ℕ) :
    AdjoinRoot.mk P (squareRep P p j) = AdjoinRoot.mk P p ^ (2^j) := by
  induction j with
  | zero => rw [squareRep,Nat.pow_zero,pow_one]
  | succ j ih =>
    rw [squareRep,← AdjoinRoot.modByMonicHom_mk m,AdjoinRoot.mk_leftInverse m,
      map_pow,ih,Nat.pow_succ,pow_mul]

variable [DecidableEq F]

def bitPoly (F : Type) [Field F] [DecidableEq F] (v : Fin u → Bool) : F[X] :=
  ofFn u (fun i => if v i then 1 else 0)

theorem bitPoly_inj : Function.Injective (bitPoly (u := u) F) := by
  intro v w eq
  have h := injective_ofFn u eq
  funext i
  have e := congrFun h i
  cases x : v i <;> cases y : w i <;> simp [x,y] at e ⊢

theorem bitPoly_distinct (m : P.Monic) (size : P.natDegree = u) (pos : 0 < u) :
    Function.Injective (fun v : Fin u → Bool => AdjoinRoot.mk P (bitPoly F v)) := by
  intro v w eq
  apply bitPoly_inj (F := F)
  by_contra ne
  have h (x : Fin u → Bool) : (bitPoly F x).natDegree < P.natDegree :=
    (ofFn_natDegree_lt pos _).trans_eq size.symm
  have deg := (natDegree_sub_le (bitPoly F v) (bitPoly F w)).trans_lt (max_lt (h v) (h w))
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt m (sub_ne_zero.mpr ne) deg
    (by rw [map_sub]; exact sub_eq_zero.mpr eq)

end CubicHP.Code
