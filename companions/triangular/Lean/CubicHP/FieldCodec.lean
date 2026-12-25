module

public import CubicHP.SolveProduct
public import CubicHP.Correcting

/-! An executable encoder and decoder given a finite field and
    a bijective binary labeling. The specification uses only bit distance. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] {d k : ℕ}
def coefficients (F : Type) [Field F] (x : Assignment d) (i : Fin d) : F :=
  if x i = 0 then 0 else 1

theorem unbits (F : Type) [Field F] [DecidableEq F] (x : Assignment d) (i : Fin d) :
    (if coefficients F x i = 0 then (0 : Bit) else 1) = x i := by
  by_cases h : x i = 0
  · simp [coefficients,h]
  · have eq := (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ h
    simp [coefficients,eq]

variable (label : F ≃ Assignment k)

def transmit (x : Assignment d) := concat label (evaluate (coefficients F x))

def points : Fin (2^k) ≃ F := finFunctionFinEquiv.symm.trans label.symm

def restore (d : ℕ) (y : Assignment (2^k*2^k)) : Assignment d :=
  let z := Linear.store (points label).symm (symbols label y)
  let a := locateRows d (2^k/8) (points label) z.get
  let b := coeffs (points label) a.get
  fun i => if b.get i = 0 then 0 else 1

variable [Fintype F]
theorem restore_correct (pos : 0 < d) (size : 4*d ≤ 2^k)
    (x : Assignment d) (y : Assignment (2^k*2^k))
    (near : 32 * distance y (transmit label x) < 2^k*2^k) : restore label d y = x := by
  have card : Fintype.card F = 2^k :=
    (Fintype.card_congr (label.trans finFunctionFinEquiv)).trans (Fintype.card_fin _)
  have space : d+2*(2^k/8) ≤ Fintype.card F := by omega
  let P := ofFn d (coefficients F x)
  have deg : P.natDegree < d := ofFn_natDegree_lt pos _
  have err : (errors (symbols label y) P).card ≤ 2^k/8 := by
    unfold transmit at near
    rw [show evaluate (coefficients F x) = fun a => P.eval a from funext (evaluate_eq _)] at near
    exact symbol_bound label near
  have eq := unique_product deg space err (locate_ok (points label) (solvable deg err))
  have recov := coefficients_eq (points label) _ (coefficients F x) pos space eq
  funext i
  simp only [restore,Linear.store_eq,recov,unbits]

def fieldCodec (pos : 0 < d) (size : 4*d ≤ 2^k) : Codec d (2^k*2^k) :=
  ⟨transmit label,restore label d,restore_correct label pos size⟩

end CubicHP.Witness
