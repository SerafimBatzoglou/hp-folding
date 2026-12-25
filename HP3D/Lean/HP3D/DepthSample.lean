module

public import HP3D.DepthInterval

/-! Simultaneous width, income, residual and window estimates in either orientation on every long sample interval. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Posts Parse
noncomputable section

def Quality (j : ℕ) (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ) (m : ℕ) (a : Gaps) :=
  |((stream j a).length:ℝ)-a.length*χ| ≤ δ*a.length ∧
  a.length*(V-δ) ≤ income (Bid.variableDepth j).money a ∧
  expected j a ≤ a.length*(χ*totalEdges (key j).k p+δ) ∧
  Accurate j χ p (δ*χ/8) m a

variable {L : Limit} {j : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}

theorem Rates.quality (h : Rates L j χ p) (hj : j<12)
    (v : Regular L (income (Bid.variableDepth j).money) V) (d : 0 < δ) :
    ∀ᶠ t in L.net, ∀ i n, i+n ≤ t.len → t.span ≤ n → ∀ f,
      Quality j χ V p δ t.span (orient f (t.partWord i n)) := by
  have u := h.pos
  filter_upwards [h.width.long d,v.long d,h.mean.long d,
    h.accurate (show 0 < δ*χ/8 by positivity)] with t w a b c
  intro i n e z f
  refine ⟨?_,?_,?_,c i n e f⟩
  · cases f <;> simpa [orient,reverse_width,t.size_part e] using w i n e z
  · have x : (n:ℝ)*(V-δ) ≤ income (Bid.variableDepth j).money (t.partWord i n) := by
      linarith only [(abs_le.mp (a i n e z)).1]
    cases f <;> simpa [orient,income_rev j hj,t.size_part e] using x
  have x : expected j (t.partWord i n) ≤ n*(χ*totalEdges (key j).k p+δ) := by
    linarith only [(abs_le.mp (b i n e z)).2,
      mul_le_mul_of_nonneg_left h.paid (Nat.cast_nonneg (α:=ℝ) n)]
  cases f <;> simpa [orient,expected_rev,t.size_part e] using x

structure Panel (j : ℕ) (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ) (s : ℕ) (a : Gaps) where
  row : Row (key j).k
  ready : Prepared (j:=j) p δ s a row
  estimate : ∀ x z : ℤ, 2*(a.length*V+row.word.length) ≤
    (volume (row.sites x z):ℝ)+2*(row.paid+(positives row.word:ℝ))+
    4*((key j).k+1:ℝ)+2*a.length*(χ*totalEdges (key j).k p)+4*a.length*δ

theorem Rates.panel (h : Rates L j χ p) (hj : j < 12) {a : Gaps} {m s : ℕ}
    (g : Quality j χ V p δ m a) (d : 0 < δ) (e : δ ≤ 1)
    (l : 40000 ≤ δ*s) (u : m+6147 ≤ s) (z : 0 < (stream j a).length) :
    Nonempty (Panel j χ V p δ s a) := by
  obtain ⟨r,b⟩ := prepare (h.frequent d e g.2.2.2 l u) z
  exact ⟨r,b,fun x z => b.bound hj x z g.2.1 g.2.2.1⟩

end

end HP3D.Profile.Runs.Depth
