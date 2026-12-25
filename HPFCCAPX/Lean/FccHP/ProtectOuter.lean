module

public import FccHP.ProtectQuotient

/-! Executable recovery of the full coefficient array by two linear
solves whenever the Hamming error count fits the specified radius. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}

variable [DecidableEq K]


def extract (number : Fin q ≃ K) (s : Answer K t e) :=
  Linear.solve (Equiv.refl _) (quotient_system number s)

def correctedArray (number : Fin q ≃ K) (t e : ℕ) (y : Fin q → K) : _root_.Vector K t :=
  let idx : Fin ((t+e)+(e+1)) ≃ Unknown t e := finSumFinEquiv.symm
  let first := equations number t e y
  let data := Linear.loop idx first.length first
  let second := quotient_system number (Linear.fetch idx data)
  Linear.loop (Equiv.refl _) second.length second

def correct (number : Fin q ≃ K) (t e : ℕ) (y : Fin q → K) :=
  Linear.fetch (Equiv.refl _) (correctedArray number t e y)

theorem correct_eq (pos : 0 < t) (space : t+2*e ≤ q)
    (few : hammingDist (samples number f) y ≤ e) : correct number t e y = f := by
  let s := solve number t e y
  have ok : Linear.Solution (equations number t e y) s := solved pos few
  have eq := identity pos space few ok
  have orig : Linear.Solution (quotient_system number s) f :=
    (quotient_correct pos (by omega)).mpr eq
  have cand : Linear.Solution (quotient_system number s) (correct number t e y) :=
    Linear.solve_ok (Equiv.refl _) orig
  have a := (quotient_correct pos (by omega)).mp cand
  have same := mul_right_cancel₀ (den_nonzero ok) (a.symm.trans eq)
  funext i
  rw [← read_coefficient (correct number t e y) i,same,read_coefficient]

end FccHP.Protect
