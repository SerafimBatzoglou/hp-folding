module

public import FccHP.CompareGain

/-! Choose a fixed walk scale depending only on the alphabet. Keep the final size bound symbolic. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

def target (s : ℕ) :=
  3072*(6*Normalize.factor*loss s+5*s+2*loss s)+1

theorem target_positive (s : ℕ) : 0 < target s := Nat.succ_pos _

theorem price_ok (s : ℕ) (h : target s ≤ t) :
    3072 * price Normalize.factor (loss s) s ≤ (t:ℚ) := by
  have u := Nat.le_trans (Nat.le_succ _) h
  unfold price
  exact_mod_cast u

theorem next_nonneg {a : ℚ} (t : ℕ) (h : 0 ≤ a) : 0 ≤ next t a :=
  le_min (mul_nonneg (by decide) h) (div_nonneg zero_le_one (Nat.cast_nonneg t))

theorem improve {a δ u v x y z : ℚ} (s : ℕ) (large : target s ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hx : 0 ≤ x) (hz : z ≤ 1)
    (ha : 0 ≤ a) (old : a*x ≤ Normalize.factor*δ)
    (change : y ≤ Normalize.factor*δ + 5*s*u) (dist : z ≤ x+y)
    (power : min 1 (t*δ) ≤ loss s*(2*u)) (compress : u ≤ 3072*v) :
    next t a * z ≤ v := by
  have p : (1:ℚ) ≤ t := by exact_mod_cast (target_positive s).trans_le large
  have pos : (0:ℚ) < t := by linarith
  have k : next t a ≤ 1/t := min_le_right _ _
  have cap : (t:ℚ)*next t a ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ pos).mp k
  exact gain pos (price_ok s large) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hu hv hd hx hz (next_nonneg t ha) (k.trans ((div_le_iff₀ pos).mpr (by rw [one_mul]; exact p)))
    (min_le_left _ _) cap old change dist power compress

end FccHP.Compare
