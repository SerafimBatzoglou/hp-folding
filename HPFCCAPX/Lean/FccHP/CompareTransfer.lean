module

public import FccHP.CompareThreshold

/-! Transfer proximity from the original graph through normalized walking and input comparisons. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A] (H : Channel A)

variable [Fintype V] [Fintype A] (M : Menu A) (w : Assignment A m N t)

omit [Fintype V] in
theorem amplification (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    min 1 ((t:ℚ)*rate (graph S) (labels S M w)) ≤
      loss (Fintype.card A) * (2*rate (network S H t) w) := by
  have hn : 0 < count m N := by have := size_count h le; omega
  exact (amplify M (partner m N) (equality S) hn pos (rule S) (reports w)).trans
    (mul_le_mul_of_nonneg_left (bound_main S H w pos h le) (Nat.cast_nonneg _))

theorem transfer (h : 0 < N) (le : N ≤ m) (large : target (Fintype.card A) ≤ t)
    {a v : ℚ} (ha : 0 ≤ a) (hv : 0 ≤ v) (c : Word N)
    (old : a * diff c (bits S (previous S M w)) ≤ rate S.graph (previous S M w))
    (compress : rate (network S H t) w ≤ 3072*v) :
    next t a * diff c (raw H w) ≤ v := by
  let : NeZero N := ⟨h.ne'⟩
  have pos := (target_positive _).trans_le large
  have q := old.trans (rate_cost S M (labels S M w) h le)
  have d := raw_error S H M w pos h le
  have k := bound_check S H w pos h le
  have shift := d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k
    (Nat.cast_nonneg (α := ℚ) (Fintype.card A))))
  rw [← mul_assoc (↑(Fintype.card A) : ℚ),mul_comm (↑(Fintype.card A) : ℚ) 5] at shift
  exact improve _ large (rate_nn _ _) hv (rate_nn _ _) (diff_nonneg _ _) (diff_one _ _)
    ha q shift (triangle _ _ _) (amplification S H M w pos h le) compress

end FccHP.Compare
