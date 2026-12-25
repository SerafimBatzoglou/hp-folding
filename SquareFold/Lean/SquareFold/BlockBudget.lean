module

public import SquareFold.BlockScreen

/-! Arithmetic of the two complementary blocks. No approximation
theorem depends on their existence until the geometric proof is supplied. -/
@[expose] public section
namespace SquareFold.Middle

def blockTarget (W k : ℤ) : ℤ := (W+k+3)/2

/-- An X block of b units, d doubles, faces s sites in u outside
Y units. The last premise is the whole-unit matching bound. -/
theorem outside_limit {W k b d s u : ℤ}
    (large : blockTarget W k ≤ b) (few : 3*d ≤ W)
    (pd : 0 ≤ d) (pb : 0 ≤ b) (sing : 2*u-s ≤ k+2)
    (upper : s ≤ 2*u)
    (score : min b u + min (min b u) d + min (min b u) (s-u) < W) :
    s+d ≤ W-1 := by
  unfold blockTarget at large
  omega

/-- The site and unit counts needed from one block. Here a₀ and s
are the site counts on its two sides, b and u their unit counts. -/
structure Outside (W k a₀ b s u : ℤ) : Prop where
  large : blockTarget W k ≤ b
  positive : 0 ≤ b
  doubles : b ≤ a₀
  singles : 2*u-s ≤ k+2
  cover : s ≤ 2*u
  score : min b u + min (min b u) (a₀-b) + min (min b u) (s-u) < W

theorem two_blocks {W L x k r a₁ a₂ b₁ b₂ s₁ s₂ u₁ u₂ : ℤ}
    (first : Outside W k a₁ b₁ s₁ u₁) (second : Outside W k a₂ b₂ s₂ u₂)
    (few : 3*x ≤ W) (divide : a₁-b₁+(a₂-b₂) = x)
    (both : L+r-3 ≤ s₁+s₂) :
    r ≤ 2*(W-1)-L-x+3 := by
  have a := first.doubles
  have b := second.doubles
  have := outside_limit first.large (by omega) (sub_nonneg.mpr a) first.positive
    first.singles first.cover first.score
  have := outside_limit second.large (by omega) (sub_nonneg.mpr b) second.positive
    second.singles second.cover second.score
  omega

end SquareFold.Middle
