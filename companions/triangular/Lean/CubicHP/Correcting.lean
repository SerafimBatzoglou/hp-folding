module

public import CubicHP.Reconstruct

/-! Assemble the binary inner code and the polynomial outer code.
    There are q evaluations of q bits each and q/8 correctable symbols. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] {d k : ℕ}

def message (F : Type) [Field F] [DecidableEq F] (x : Assignment d) :=
  Polynomial.ofFn d (fun i => if x i = 0 then (0 : F) else 1)

def bits (d : ℕ) (P : F[X]) : Assignment d := fun i => if P.coeff i.val = 0 then 0 else 1

theorem bits_message (F : Type) [Field F] [DecidableEq F] (x : Assignment d) :
    bits d (message F x) = x := by
  funext i
  rw [bits,message,ofFn_coeff_eq_val_of_lt _ i.isLt]
  by_cases h : x i = 0
  · simp [h]
  · have eq := (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ h
    simp [eq]

variable (label : F ≃ Assignment k)
def send (x : Assignment d) := concat label (fun i => (message F x).eval i)
noncomputable def receive (S : Solver F d (2^k/8)) (y : Assignment (2^k*2^k)) :=
  bits d (reconstruct S (symbols label y))

variable [Fintype F]
theorem correct (S : Solver F d (2^k/8)) (pos : 0 < d) (size : 4*d ≤ 2^k)
    (x : Assignment d) (y : Assignment (2^k*2^k))
    (near : 32 * distance y (send label x) < 2^k*2^k) : receive label S y = x := by
  have card : Fintype.card F = 2^k :=
    (Fintype.card_congr (label.trans finFunctionFinEquiv)).trans (Fintype.card_fin _)
  have space : d+2*(2^k/8) ≤ Fintype.card F := by omega
  have deg : (message F x).natDegree < d := ofFn_natDegree_lt pos _
  have err : (errors (symbols label y) (message F x)).card ≤ 2^k/8 :=
    symbol_bound label near
  rw [receive,reconstruct_eq S deg space err,bits_message]

noncomputable def codec (S : Solver F d (2^k/8)) (pos : 0 < d) (size : 4*d ≤ 2^k) :
    Codec d (2^k*2^k) :=
  ⟨send label,receive label S,correct label S pos size⟩

end CubicHP.Witness
