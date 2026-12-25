module

public import HP3D.ReturnMean
public import HP3D.ReturnOrder

/-! Independent probabilities at the tested displacements. The integer calculation is the exact mean for the constant lower rates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

structure Rates where
  pair : ℕ → ℝ
  triple : ℝ
  unit : ∀ i, pair i ∈ Set.Icc (0:ℝ) 1
  near : triple ∈ Set.Icc (0:ℝ) (pair 0)

namespace Rates

def more (r : Rates) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => p i
  | m+1, i => (1-r.pair i)*p i + r.pair i * r.more p m (i+1)

def test (r : Rates) (m : ℕ) (p : Side → ℝ) :=
  (1-r.pair 0)*p (0,false) +
  (r.pair 0-r.triple)*r.more (fun i => p (i,false)) m 1 +
  r.triple*r.more (fun i => p (i,true)) m 1

def reward (r s : Rates) (p : Side → Side → ℝ) :=
  r.test 7 fun i => s.test 5 (p i)

end Rates

variable {lo : ℕ}

theorem pair_le (h : lo ≤ 1000) : pair lo ≤ 3000 := by unfold pair; omega
theorem triple_le (h : lo ≤ 1000) : triple lo ≤ pair lo := by unfold pair triple; omega

def base (lo : ℕ) (h : lo ≤ 1000) : Rates where
  pair := fun _ => (pair lo:ℝ)/3000
  triple := (triple lo:ℝ)/3000
  unit _ := ⟨by positivity,(div_le_iff₀ (by norm_num : (0:ℝ)<3000)).mpr
    (by rw [one_mul]; exact_mod_cast pair_le h)⟩
  near := ⟨by positivity,div_le_div_of_nonneg_right
    (by exact_mod_cast triple_le h) (by norm_num)⟩

theorem exact_rest (h : lo ≤ 1000) (p : ℕ → ℕ) (m i : ℕ) :
    (3000:ℝ)^m * (base lo h).more (fun u => p u) m i = (rest lo p m i:ℝ) := by
  induction m generalizing i with
  | zero => simp [Rates.more,rest]
  | succ m ih =>
    rw [rest,Rates.more,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (pair_le h),
      Nat.cast_ofNat,← ih]
    simp only [base]
    ring

theorem exact_side (h : lo ≤ 1000) (p : Side → ℕ) (m : ℕ) :
    (3000:ℝ)^(m+1) * (base lo h).test m (fun i => p i) = (side lo m p:ℝ) := by
  rw [Rates.test,side,pow_succ]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (pair_le h),
    Nat.cast_sub (triple_le h),Nat.cast_ofNat,← exact_rest h]
  simp only [base]
  ring

theorem Rates.more_scale (r : Rates) (c : ℝ) (p : ℕ → ℝ) (m i : ℕ) :
    r.more (fun i => c*p i) m i = c*r.more p m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [more,ih]
    ring

theorem Rates.test_scale (r : Rates) (c : ℝ) (p : Side → ℝ) (m : ℕ) :
    r.test m (fun i => c*p i) = c*r.test m p := by
  unfold test
  rw [more_scale r c (fun i => p (i,false)), more_scale r c (fun i => p (i,true))]
  ring

theorem exact_mean (h : lo ≤ 1000) (p : Side → Side → ℕ) :
    (3000:ℝ)^14 * (base lo h).reward (base lo h) (fun i j => p i j) =
    (mean lo p : ℝ) := by
  rw [Rates.reward,mean,← exact_side h]
  simp only [← exact_side h]
  rw [Rates.test_scale (base lo h) _ (fun i => (base lo h).test 5 (fun j => p i j))]
  ring

end

end HP3D.Profile.Runs.Returns
