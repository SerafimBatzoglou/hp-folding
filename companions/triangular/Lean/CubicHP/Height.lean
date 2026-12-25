module

public import CubicHP.Cascade

/-! Find the first positive height whose root symbol holds all
    endpoint list indices. The test uses the binary length of 6g. -/
@[expose] public section
namespace CubicHP.Code

def search (r b : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let i := search r b t
    if b < bits r i then i else i+1

def height (r g : ℕ) := search r (6*g).log2 (6*g).log2

variable {r : ℕ}

theorem scale_grows (h : 4096 ≤ r) (i : ℕ) : i+1 ≤ scale r i := by
  induction i with
  | zero => rw [scale]; omega
  | succ i ih =>
    have := scale_jump h i
    omega

theorem enough_bits (r b t : ℕ) :
    b < bits r (search r b t) ∨ search r b t = t+1 := by
  induction t with
  | zero => exact Or.inr rfl
  | succ i ih =>
    rw [search]
    split
    · exact Or.inl (by assumption)
    · exact Or.inr (congrArg Nat.succ (ih.resolve_left (by assumption)))

theorem search_pos (r b t : ℕ) : 0 < search r b t := by
  induction t with
  | zero => exact Nat.one_pos
  | succ t ih => rw [search]; split <;> omega

theorem search_tight (r b t : ℕ) :
    search r b t = 1 ∨ bits r (search r b t - 1) ≤ b := by
  induction t with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [search]
    split
    · exact ih
    · exact Or.inr (Nat.le_of_not_gt (by assumption))

theorem width_bound (h : 4096 ≤ r) (g : ℕ) : (6*g).log2 < bits r (height r g) := by
  unfold height
  rcases enough_bits r (6*g).log2 (6*g).log2 with a|a
  · exact a
  · rw [a,bits]
    have := (scale_grows h ((6*g).log2+1)).trans (Nat.le_pow (b := 4) (by decide))
    omega

theorem height_ok (h : 4096 ≤ r) (g : ℕ) : 6*g < 2^(bits r (height r g)) :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (width_bound h g))

end CubicHP.Code
