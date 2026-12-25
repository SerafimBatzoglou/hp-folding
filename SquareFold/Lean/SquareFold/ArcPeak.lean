module

public import SquareFold.ArcCounts

/-! Use an isolated group from the first slot without deleting any
of its centers. Only the other block can lose two boundary centers. -/
@[expose] public section
namespace SquareFold.Swing

/-- The number of slots used in a single interval is n−top.
For two intervals their lengths sum to n−top+1. -/
structure Windows (x : ℕ → ℕ) (n top : ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j
  one : ∀ i, i ≤ top → x (i+(n-top)) ≤ x i + (top+2)
  two : ∀ i m l t, 1 ≤ m → m ≤ n-top → 1 ≤ l → i+l ≤ top →
    t = l ∨ t+l = top+1 →
    x (i+m) ≤ x i + (t+1) ∨ x (i+(n-top)+l) ≤ x (i+m+l-1) + (top+2-t)

structure FirstSlot (x : ℕ → ℕ) (n t top : ℕ) : Prop extends Windows x n top where
  first : x 0 + t ≤ x 1
  left : x (n-top) ≤ x 0 + (top+2)
  right : x n + x 1 ≤ x (top+1) + x 0 + (top+2)
  mixed : ∀ l k, 1 ≤ l → l ≤ top → k = l ∨ k+l = (top+1) →
    k ≤ t → x (l+(n-top)) ≤ x l + ((top+2)-k)

namespace FirstSlot
variable {x : ℕ → ℕ} {t : ℕ}

theorem seventeen (p : FirstSlot x 17 t 13) (a : x 0 + 34 ≤ x 17) : t ≤ 11 := by
  apply Classical.byContradiction
  intro bad
  have := p.first
  have := p.left
  have := p.right
  have := p.mono 2 4 (by decide) (by decide)
  have := p.mixed 2 12 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 10 10 (by decide) (by decide) (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

theorem eighteen (p : FirstSlot x 18 t 13) (a : x 0 + 33 ≤ x 18) : t ≤ 9 := by
  apply Classical.byContradiction
  intro bad
  have := p.first
  have := p.left
  have := p.right
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mixed 4 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 9 9 (by decide) (by decide) (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

end FirstSlot
end SquareFold.Swing
