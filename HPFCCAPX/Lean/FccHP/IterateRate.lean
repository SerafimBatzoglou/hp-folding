module

public import FccHP.IterateGood

/-! The ceiling logarithm of the original number of tests suffices to reach an absolute coefficient. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

variable {B : System N} {W : Word N → Prop} {a b : ℚ}

def iterRate (t : ℕ) (a : ℚ) : ℕ → ℚ
  | 0 => a
  | k+1 => Compare.next t (iterRate t a k)

theorem iter_bound (t : ℕ) (a : ℚ) (k : ℕ) :
    min (2^k*a) (1/t) ≤ iterRate t a k := by
  induction k with
  | zero => simp [iterRate]
  | succ k ih =>
    rw [iterRate,Compare.next,pow_succ]
    refine le_min ?_ (min_le_right _ _)
    rcases le_total (2^k*a) (1/t) with h|h
    · rw [min_eq_left h] at ih
      exact (min_le_left _ _).trans (by linarith only [ih])
    rw [min_eq_right h] at ih
    have g : (0:ℚ) ≤ 1/t := div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact (min_le_right _ _).trans (by linarith only [ih,g])

theorem cap_reached (pos : 0 < t) (hm : 0 < m) :
    1/(t:ℚ) ≤ iterRate t (1/m) (Nat.clog 2 m) := by
  apply le_trans _ (iter_bound _ _ _)
  have h : 1/(t:ℚ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.succ_le_of_lt pos
  refine le_min (h.trans ?_) le_rfl
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m

def System.run (t : ℕ) (B : System N) : ℕ → System N
  | 0 => B
  | k+1 => (run t B k).step t

theorem Good.run (p : Good B W a) (big : target 16 ≤ t) (k : ℕ) :
    Good (B.run t k) W (iterRate t a k) := by
  induction k with
  | zero => exact p
  | succ k ih => exact ih.step big

def System.amplified (t : ℕ) (B : System N) := B.run t (Nat.clog 2 B.tests)

theorem Exact.amplified (p : Exact B W) (big : target 16 ≤ t) :
    Good (B.amplified t) W (1/t) :=
  (p.start.run big _).weaken
    (cap_reached ((target_positive _).trans_le big) (p.pos.trans_le p.enough))
    (div_nonneg zero_le_one (Nat.cast_nonneg _))
end FccHP.Iterate
