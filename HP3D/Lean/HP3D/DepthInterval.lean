module

public import HP3D.DepthFrequency

/-! For an actual interval in either orientation, residual and income depend only on its rates. The same physical row works for every allowed translation. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Posts Parse
noncomputable section

structure Prepared {j : ℕ} (p : ℕ → ℝ) (δ : ℝ) (s : ℕ) (a : Gaps)
    (r : Row (key j).k) : Prop where
  blocks : r.blocks=sequenceOf j a
  part : ∃ x y, a=x++r.word++y
  uniform : Frequent (key j).k p δ s r.posts

variable {j s : ℕ} {p : ℕ → ℝ} {δ : ℝ} {a : Gaps} {r : Row (key j).k}

theorem Prepared.posts (h : Prepared (j:=j) p δ s a r) : r.posts=stream j a := by
  rw [Row.posts,h.blocks,stream]

theorem Prepared.width (h : Prepared (j:=j) p δ s a r) : r.len=(stream j a).length := by
  rw [← h.posts,r.size]

theorem Prepared.due (h : Prepared (j:=j) p δ s a r) :
    (r.blocks.map (owed (key j))).sum=expected j a := by
  rw [← row_invoice,expected,← h.posts,r.size]

theorem prepare (f : Frequent (key j).k p δ s (stream j a))
    (e : 0 < (stream j a).length) :
    ∃ r, Prepared (j:=j) p δ s a r := by
  rcases parse j a with u|⟨r,x,y,g,b,_⟩
  · simp [stream,u] at e
  exact ⟨r,g,⟨x,y,b⟩,by rwa [Row.posts,g]⟩

theorem Prepared.bound (h : Prepared (j:=j) p δ s a r) (hj : j < 12)
    (x z : ℤ) {V E n : ℝ} (v : n*(V-δ) ≤ income (Bid.variableDepth j).money a)
    (g : expected j a ≤ n*(E+δ)) :
    2*(n*V+r.word.length) ≤ (volume (r.sites x z):ℝ)+2*(r.paid+(positives r.word:ℝ))+
      4*((key j).k+1:ℝ)+2*n*E+4*n*δ := by
  have d := payment hj h.blocks x z
  rw [h.due] at d
  linarith only [v,g,d]

end

end HP3D.Profile.Runs.Depth
