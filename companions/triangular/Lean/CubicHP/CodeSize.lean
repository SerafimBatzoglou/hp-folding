module

public import CubicHP.Height

/-! Uniform bounds on packet count and root bit width. The constant
    terms depend on the fixed approximation parameter, not the graph. -/
@[expose] public section
namespace CubicHP.Code

def packets (r g : ℕ) := count r (height r g) 1

theorem packets_eq (r g : ℕ) : packets r g = span r (height r g) := by
  rw [packets,count_eq,Nat.one_mul]

theorem packets_min (r g : ℕ) : 2^(2*r) ≤ packets r g := by
  rw [packets_eq]
  have pos : 0 < height r g := search_pos ..
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hi]
  exact span_min r i

variable {r : ℕ}

theorem span_small (h : 4096 ≤ r) (i : ℕ) : span r (i+1) ≤ 2^(bits r i) := by
  refine (span_bound h i).trans (Nat.pow_le_pow_right (by decide) ?_)
  have := h.trans (scale_le r i)
  refine (Nat.mul_le_mul_right _ (show 3 ≤ scale r i by omega)).trans ?_
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)

theorem packets_max (h : 4096 ≤ r) (g : ℕ) : packets r g ≤ 2^(2*r) + 6*g := by
  rw [packets_eq]
  have pos : 0 < height r g := search_pos ..
  have tight : height r g = 1 ∨ bits r (height r g - 1) ≤ (6*g).log2 := search_tight ..
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hi] at tight ⊢
  rcases tight with one|le
  · rw [one,span,span,Nat.mul_one,ports,scale]
    omega
  · have big := h.trans (scale_le r i)
    have p : 0 < bits r i := Nat.pow_pos (by omega : 0 < scale r i)
    change bits r i ≤ (6*g).log2 at le
    have nz : 6*g ≠ 0 := by
      intro zero
      rw [zero] at le
      exact Nat.not_lt_of_ge le p
    exact ((span_small h i).trans ((Nat.pow_le_pow_right (by decide) le).trans
      (Nat.log2_self_le nz))).trans (Nat.le_add_left _ _)

theorem root_width (r g : ℕ) :
    bits r (height r g) ≤ r^8 + (6*g).log2^2 := by
  have pos : 0 < height r g := search_pos ..
  have tight : height r g = 1 ∨ bits r (height r g - 1) ≤ (6*g).log2 := search_tight ..
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hi] at tight ⊢
  rcases tight with one|le
  · rw [one,bits_step,scale]
    omega
  · change bits r i ≤ (6*g).log2 at le
    have bound := Nat.pow_le_pow_left le 2
    rw [bits,← Nat.pow_mul] at bound
    rw [bits_step]
    exact bound.trans (Nat.le_add_left _ _)

end CubicHP.Code
