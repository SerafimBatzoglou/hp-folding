module

public import FccHP.SourceReduction

/-! A polynomial bound in the source input length for the whole circuit description and resulting FCC word. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Threshold
variable {P : Problem} (A : Algorithm P)

namespace Algorithm
open Polynomial

noncomputable def L : Polynomial ℕ := C 2*Polynomial.X+1+A.length

noncomputable def T := A.evaluator.time.comp A.L

noncomputable def gates :=
  let r := A.L + C 2 * A.T
  let d := C A.alphabet
  let w := (r+r+1)*d
  w * (C 2*(A.length+1)+C 2) +
    A.T*(w*(1+d*((1+d*(1+1))+1))) + (A.L+A.T+1)*(1+d*(1+1))

theorem gates_le (u : Data) : (A.input u).n ≤ A.gates.eval u.length := by
  have p := Compiler.size A.evaluator A.index u (A.cap u)
  simp only [gates,T,L,eval_comp,eval_add,eval_mul,eval_one,eval_X,eval_C]
  exact p

noncomputable def description :=
  C 3 * (A.length+1 + A.gates + (A.L+A.T) + C 3)^2

theorem description_le (u : Data) : (A.input u).pack.length ≤ A.description.eval u.length := by
  refine (A.input u).lengths.2.trans ?_
  simp only [description,eval_mul,eval_pow,eval_C,eval_add,eval_one]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (le_refl _) (A.gates_le u)) ?_) _) _)
  simp only [T,L,eval_comp,eval_add,eval_mul,eval_one,eval_X,eval_C]
  exact le_refl _

noncomputable def wordBound (R : ℚ) :=
  C (Valuation.Objective.coefficient A.b A.lower R) *
    A.description ^ Valuation.degree (Compare.target 16)

theorem word_length {R : ℚ} (r : 1 < R) (u : Data) :
    (A.instanceMap r u).length ≤ (A.wordBound R).eval u.length := by
  refine (Format.sizes A.lower r (A.input u).pack []).1.trans ?_
  rw [wordBound,eval_mul,eval_C,eval_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (A.description_le u) _)

end Algorithm

end FccHP.Source
