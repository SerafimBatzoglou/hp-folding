module

public import HP3D.UpperPrice

/-! Small bounded loops whose truth is reduced by the kernel. -/
@[expose] public section
namespace HP3D.Check

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem every_spec (n : ℕ) (p : ℕ → Bool) : every n p ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,r⟩ i e => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)).elim
      (h i) (fun eq => eq.symm ▸ r),
      fun h => ⟨fun i e => h i (by omega),h n (by omega)⟩⟩

def get (word pos bits : ℕ) : ℕ := (word >>> (pos * bits)) % (2^bits)

theorem get_lt (word pos bits : ℕ) : get word pos bits < 2^bits :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

end HP3D.Check
