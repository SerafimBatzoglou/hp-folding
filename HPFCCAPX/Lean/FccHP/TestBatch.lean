module

public import FccHP.TestExact
public import FccHP.SplitUnbounded

/-! Compile a whole family of tests without an assignment. The number
of clauses increases by exactly 2^w times (w+2) per test. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {bits tests : Fin J → ℕ} {A : ∀ i, System (bits i) (tests i) w}

abbrev bitCounts (bits tests : Fin J → ℕ) (w : ℕ) (i : Fin J) := vars (bits i) (tests i) w
abbrev counts (tests : Fin J → ℕ) (w : ℕ) (i : Fin J) := length (tests i) w

def formulas (A : ∀ i, System (bits i) (tests i) w) (i : Fin J) :
    Formula (bitCounts bits tests w i) (counts tests w i) := build (A i)

def expanded (A : ∀ i, System (bits i) (tests i) w) :=
  Split.family (formulas A) (Split.routers (formulas A))

abbrev sizesAt (tests : Fin J → ℕ) (w : ℕ) :=
  sizes (Split.lengths Split.degree (counts tests w))

abbrev namesAt (tests : Fin J → ℕ) (w : ℕ) :=
  names (Split.lengths Split.degree (counts tests w))

def assignments (A : ∀ i, System (bits i) (tests i) w) (r : ℕ)
    (c : Selection (total r (sizesAt tests w))) (i : Fin J) : Assignment (bits i) :=
  restrict (tests i) w (Split.assignments (formulas A) (Split.routers (formulas A)) r c i)

theorem factor_pos (w : ℕ) : 0 < factor w :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem changes (w : ℕ) (tests : Fin J → ℕ) :
    ∑ i, counts tests w i = factor w * (∑ i, tests i) := by
  rw [Finset.mul_sum]
  rfl

def coefficient (J w r : ℕ) := Split.coefficient J Split.degree r * (factor w)^4

theorem word_bound (w r : ℕ) (tests : Fin J → ℕ) :
    Split.coefficient J Split.degree r * ((∑ i, counts tests w i)+1)^4 ≤
    coefficient J w r * ((∑ i, tests i)+1)^4 := by
  rw [coefficient,mul_assoc,← mul_pow,changes,mul_add,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (factor_pos w) _) _)

theorem relative (T : System v m w) (b : Assignment (vars v m w))
    (h : factor w*K*(Clause.failures (build T) b).card < length m w) :
    K*(failures T (restrict m w b)).card < m := by
  rw [Nat.mul_assoc] at h
  exact (Nat.mul_le_mul_left _ (recovery T b)).trans_lt (Nat.lt_of_mul_lt_mul_left h)

end FccHP.Test
