module

public import CubicHP.FieldTests
public import Mathlib.Data.Fintype.BigOperators

/-! Count distinct functions on the image instead of solving the
    homogeneous interpolation system. This counts all input positions
    including coinciding outputs, without choosing one preimage. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial
variable {F : Type} [Field F] [DecidableEq F] {a b q k : ℕ} {B : Type}
  {M : Matrix (Fin a) (Fin a) F[X]} {s : Finset B} {read : B → Fin a → F} {port : B → F}

def Reads (s : Finset B) (port : B → F) (read : B → Fin a → F)
    (M : Matrix (Fin a) (Fin a) F[X]) (π : Fin q → F) :=
  ∀ i : Fin a, ∀ t : Fin q, ∃ x : ↥s,
    port x = π t ∧ ∀ j, read x j = (M i j).eval (π t)

theorem Reads.injective {π : Fin q → F} (h : Reads s port read M π)
    (inj : Function.Injective π) (mat : Function.Injective M.mulVec)
    (pos : 0 < b) (le : b+k ≤ q) (deg : ∀ i j, (M i j).natDegree ≤ k) :
    Function.Injective (observe (b := b) read port s) := by
  intro c d eq
  apply coeff_inj
  apply mat
  funext i
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
  · intro t
    obtain ⟨x,p,r⟩ := h i t
    rw [← observe_eq M c x i _ p r,← observe_eq M d x i _ p r,eq]
  · rw [Fintype.card_fin]
    exact max_lt (row_degree M c pos le deg i) (row_degree M d pos le deg i)

theorem Reads.count [Fintype F] {π : Fin q → F} (h : Reads s port read M π)
    (inj : Function.Injective π) (mat : Function.Injective M.mulVec)
    (deg : ∀ i j, (M i j).natDegree ≤ k) : a*(q-k) ≤ s.card := by
  classical
  by_cases pos : 0 < q-k
  · have bound := Fintype.card_le_of_injective _
      (h.injective inj mat pos (by omega) deg)
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← Nat.pow_mul] at bound
    rw [Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).mp bound
  · rw [Nat.eq_zero_of_not_pos pos,Nat.mul_zero]
    exact Nat.zero_le _

end CubicHP.Code
