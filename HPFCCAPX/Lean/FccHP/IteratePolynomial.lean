module

public import FccHP.IterateRate

/-! A polynomial bound on all successive graph sizes for a fixed scale, with explicit exponent. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

variable {B : System N} {W : Word N → Prop} {a b : ℚ}

def System.size (B : System N) := B.vars + B.tests

theorem run_size (h : 0 < N) (le : N ≤ B.tests) (pos : 0 < t) (k : ℕ) :
    N ≤ (B.run t k).tests ∧ (B.run t k).size ≤ overhead t ^ k * B.size := by
  induction k with
  | zero => simp [System.run,le]
  | succ k ih =>
    obtain ⟨g,q⟩ := size_step (B.run t k) h ih.1 pos
    refine ⟨g,q.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans ih.2)

def exponent (t : ℕ) := Nat.clog 2 (overhead t)

theorem bound_growth (c m : ℕ) (hm : 0 < m) :
    c ^ Nat.clog 2 m ≤ (2*m) ^ Nat.clog 2 c := by
  have base : 1 < 2 := by decide
  apply le_trans (Nat.pow_le_pow_left (Nat.le_pow_clog base c) _)
  rw [← pow_mul,mul_comm (Nat.clog 2 c),pow_mul]
  exact Nat.pow_le_pow_left (Expander.cap base hm) _

theorem amplified_size (h : 0 < N) (le : N ≤ B.tests) (pos : 0 < t) :
    (B.amplified t).size ≤ (2*B.tests) ^ exponent t * B.size :=
  (run_size h le pos _).2.trans (Nat.mul_le_mul_right _
    (bound_growth (overhead t) B.tests (h.trans_le le)))

theorem amplify (p : Exact B W) (big : target 16 ≤ t) :
    Good (B.amplified t) W (1/t) ∧ (B.amplified t).size ≤ (2*B.tests) ^ exponent t * B.size :=
  ⟨p.amplified big, amplified_size p.pos p.enough ((target_positive _).trans_le big)⟩
end FccHP.Iterate
