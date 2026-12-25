module

public import SquareFold.Reduction
public import SquareFold.Credit

/-! Interfaces between physical drawings and the large-size estimate. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Large

/-- Totals that the drawings must certify for one score upper bound t.
The directed total counts half contacts summed over both priorities.
The counts on the two sides may be interchanged to ensure a ≥ b. -/
structure Ledger (m N L t : ℤ) where
  a : ℤ
  b : ℤ
  u : ℤ
  p : ℤ
  q₁ : ℤ
  q₂ : ℤ
  G₁ : ℤ
  G₂ : ℤ
  xs : List ℕ
  ys : List ℕ
  delta : ℤ
  charge : ℤ
  cover : L ≤ 2*b
  order : b ≤ a
  edges : 0 ≤ u
  incident : p ≤ u
  marked : q₁+q₂=u
  forward : Reading q₁ G₁
  reverse : Reading q₂ G₂
  isolatedX : m-u ≤ (xs.sum : ℤ)
  isolatedY : m-u ≤ (ys.sum : ℤ)
  adjustment : 0 ≤ delta
  inserts : 2*(runPairs xs ys : ℤ) + 2*xs.length*(ys.length : ℤ) + delta ≤
    2*u - (N*L+2*a*b-(2*t+1)*(a+b))
  markedInserts₁ : G₁+2*(runPairs xs ys : ℤ) - (xs.length : ℤ)*ys.length ≤
    2*u - (N*L+2*a*b-(2*t+1)*(a+b))
  markedInserts₂ : G₂+2*(runPairs xs ys : ℤ) - (xs.length : ℤ)*ys.length ≤
    2*u - (N*L+2*a*b-(2*t+1)*(a+b))
  align : 2*(2*a*(L+2*b)-4*b^2) ≤ charge
  split : charge ≤ 2*(4*a*t+4*p+2*a)

theorem ledger_bound {m N L t : ℤ} (hm : 450 ≤ m) (cnt : Pop m N L)
    (s : Ledger m N L t) : 69*(N+L+1) ≤ 200*t := by
  have j := symmetric s.xs s.ys s.isolatedX s.isolatedY s.marked s.forward s.reverse
    s.adjustment s.inserts s.markedInserts₁ s.markedInserts₂
  apply from_bounds hm cnt s.cover s.order s.edges j
  linarith only [s.align,s.split,s.incident]

/-- The numbers N, L in the ledger must be the cardinalities of the
selection actually made, in either order. -/
def Populations (w : Word) (N L : ℤ) :=
  let x : ℤ := (leftSites w (cap w)).card
  let y : ℤ := (rightSites w (cap w)).card
  (N=x ∧ L=y) ∨ (N=y ∧ L=x)

theorem populations {w : Word} {N L : ℤ} (h : Populations w N L) :
    Pop (lo w) N L ∧ N+L+1 = (cap w : ℤ) := by
  have h₁ := sizes (w := w) (c := cap w) le_rfl
  simp only [Populations,h₁.1,h₁.2] at h
  clear h₁
  unfold Pop
  by_cases hlt : lo w < hi w <;> simp only [cap,hlt,↓reduceIte] at h ⊢ <;> omega

end Large

namespace Plans
open SquareFold.Large

def Drawings (p : Plans) : Prop :=
  ∀ w, 450 ≤ lo w → ∃ N L : ℤ, Populations w N L ∧
    Nonempty (Ledger (lo w) N L (max 2 (paid (p.large w) (selected w (cap w)) : ℤ)))

theorem large_of_drawings {p : Plans} (h : p.Drawings) : p.Large := by
  intro w hw
  obtain ⟨N,L,r,⟨s⟩⟩ := h w hw
  obtain ⟨cnt,eq⟩ := populations r
  have q := ledger_bound (by omega) cnt s
  rw [eq] at q
  have hc : 901 ≤ cap w := by unfold cap; split <;> omega
  omega

theorem approximation {p : Plans} (s : p.Small) (m : p.Middle) (d : p.Drawings)
    (w : Word) (g : Fold w) : 69 * g.score ≤ 200 * (p.run w).score := by
  have t := (target_iff _ _).mp (p.reduce s m (large_of_drawings d) w)
  have h := g.le_optimum
  omega

end Plans
end SquareFold
