module

public import CubicHP.ScaleGap

/-! Executable composition of any supplied family of expanding maps.
    The recursive count follows the order of child numbering. -/
@[expose] public section
namespace CubicHP.Code

abbrev Alphabet (r i : ℕ) := Fin (bits r i) → Bool
abbrev Family (r : ℕ) :=
  (i : ℕ) → Alphabet r (i+1) × Fin (ports r i) → Alphabet r i

variable {r g : ℕ}

def Valid (γ : Family r) := ∀ i, Expands (γ i) (2^(20*scale r i)) (rate r i)

def count (r : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | i+1, n => count r i (n*ports r i)

theorem count_eq (r i n : ℕ) : count r i n = n*span r i := by
  induction i generalizing n with
  | zero => rw [count,span,Nat.mul_one]
  | succ i ih => rw [count,ih,span,Nat.mul_assoc]

def cascade (γ : Family r) : (i n : ℕ) → (Vertex → Name n (bits r i)) →
    Vertex → Name (count r i n) (r^4)
  | 0, _, u => u
  | i+1, n, u => cascade γ i (n*ports r i) (grow u (γ i))

theorem cascade_chain {G : Graph g} {γ : Family r} (h : 4096 ≤ r) (exp : Valid γ)
    (i n : ℕ) (u : Vertex → Name n (bits r i))
    (c : Chain G (r^4) n (span r i) (radius r i) (rate r i) u) :
    Chain G (r^4) (count r i n) 1 (2000*K (r^4)) (2^r) (cascade γ i n u) := by
  induction i generalizing n with
  | zero => exact c
  | succ i ih =>
    exact ih _ _ (Chain.step c (Nat.pow_pos (by decide : 0 < 2)) (exp i)
      (list_volume (h.trans (scale_le r i))) (scale_gap h i) (rate_jump h i))

end CubicHP.Code
