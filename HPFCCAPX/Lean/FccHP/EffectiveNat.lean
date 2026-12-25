module

public import FccHP.ThresholdMain
public import Mathlib.Computability.Primrec.Basic

/-! Primitive recursive threshold counts, tail exponents and dyadic precisions. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

open Primrec

theorem pow_two : Primrec (fun j : ℕ => 2^j : ℕ → ℕ) := by
  have h : Primrec₂ (fun _ x : ℕ => x*2) :=
    nat_mul.comp₂ .right (Primrec₂.const 2)
  refine (nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ,← ih]

theorem tail : Primrec Graded.tailExp :=
  nat_add.comp (const 2500) (nat_mul.comp (const 20) .id)

theorem expo : Primrec Graded.exponent := by
  have h : Primrec₂ (fun _ x : ℕ => Graded.tailExp x) := tail.comp₂ .right
  refine (nat_rec₁ 0 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [Graded.exponent,← ih]

theorem size (b : ℕ) : Primrec (count b) :=
  nat_mul.comp (const (b+1)) (pow_two.comp succ)

theorem precision_pr (b : ℕ) : Primrec (precision b) := by
  let c := Test.target (2*4) (32*Compare.target 16)
  exact pow_two.comp (nat_add.comp (nat_add.comp (nat_add.comp
    (const 12) (expo.comp (size b))) (const (4*c))) .id)

end FccHP.Effective
