module

public import FccHP.GradedWord

/-! Explicit, computable parameters for a finite family of thresholds.
The choice is deliberately generous and only depends on the precision
and a fixed recovery constant. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

def exponent : ℕ → ℕ
  | 0 => 0
  | i+1 => tailExp (exponent i)

theorem exponent_step (i : ℕ) : exponent i < exponent (i+1) := by
  rw [exponent,tailExp]
  omega

theorem exponent_mono : StrictMono exponent := strictMono_nat_of_lt_succ exponent_step

theorem elementary (t : ℕ) (h : 12 ≤ t) : t*t ≤ 2^t := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    have b := Nat.mul_le_mul_right t h
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

def parameter (J C l : ℕ) := 2^(12 + exponent J + 4*C + l)

theorem parameter_ok (J C l : ℕ) :
    let r := parameter J C l
    Large r ∧ 4*C < r ∧ ∀ i < J, r^exponent (i+1) ≤ 2^r := by
  let t := 12 + exponent J + 4*C + l
  have h : 12 ≤ t := by unfold t; omega
  have m := elementary t h
  have lt : 4*C < t := by unfold t; omega
  have a : t ≤ t*t := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨t,h,rfl⟩,lt.trans_le (a.trans m),?_⟩
  intro i u
  change (2^t)^exponent (i+1) ≤ 2^(2^t)
  rw [← pow_mul]
  have d := exponent_mono.monotone (show i+1 ≤ J by omega)
  exact two_mono ((Nat.mul_le_mul_left t (show exponent (i+1) ≤ t by unfold t; omega)).trans m)

theorem parameter_strict {J J' C l l' : ℕ} (ord : J ≤ J') (lt : l < l') :
    parameter J C l < parameter J' C l' := by
  have := exponent_mono.monotone ord
  unfold parameter
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end FccHP.Graded
