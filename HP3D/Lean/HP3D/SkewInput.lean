module

public import HP3D.SkewMeet

/-! The scale and an exact test for each oriented input panel. Deduct the backbone across the entire original panel, including singletons omitted by the parse. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

structure Panel (B M W w s : ℕ) (V p δ : ℝ) (a : Gaps) (l : List Bool) : Prop where
  real : Parsed l a
  wide : W ≤ l.length
  fits : l.length+s+20 ≤ 2*w
  freq : Frequent p δ s l
  upper : (holes l:ℝ) ≤ l.length*p+δ*B
  bill : (M:ℝ)*(V-δ)+M ≤ needed l+3/2+positives a

structure Scale (t : Sample) (n B M P W w s : ℕ) (V p δ : ℝ) : Prop where
  high : 100 ≤ n
  spare : t.n=n+8
  layout : M+2*P=B
  long : t.len=2*(t.n*B)
  room : Room n B P W w s
  shifts : 0 < s
  slack : s+30 ≤ P
  pos : 0 < δ
  prob : 0 ≤ p ∧ p ≤ 1
  panels : ∀ k, k+M ≤ t.len → ∀ r, ∃ l,
    Panel B M W w s V p δ (orient r (t.partWord k M)) l

variable {L : Limit} {χ p V δ : ℝ} {a : Gaps} {B M W w s m : ℕ}

theorem Rates.panel (h : Rates L χ p) (d : 0 < δ) (e : δ ≤ 1)
    (t : M ≤ B) (f : a.length=M) (l : 40000 ≤ δ*s) (u : m+9 ≤ s)
    (g : Accurate χ p (δ*χ/8) m a) (c : 0 < W)
    (low : W ≤ cols a) (hi : cols a+s+20 ≤ 2*w)
    (x : |(cols a:ℝ)-M*χ| ≤ δ/2*M) (y : |(gaps a:ℝ)-M*(χ*p)| ≤ δ/2*M)
    (z : (M:ℝ)*(V-δ) ≤ income Bid.skew.money a) :
    ∃ v, Panel B M W w s V p δ a v := by
  obtain ⟨r,b⟩ := invoice a
  have q := measure (sizes 1 a) r
  change (pattern r (sizes 1 a)).length=cols a ∧ holes (pattern r (sizes 1 a))=gaps a at q
  refine ⟨_,parsed r a (by omega),by omega,by omega,h.frequent d e g l u r,?_,?_⟩
  · rw [q.1,q.2]
    have a' := mul_le_mul_of_nonneg_right (abs_le.mp x).1 h.prob.1
    have b' := mul_le_mul_of_nonneg_left h.prob.2 (show 0 ≤ δ*(M:ℝ) by positivity)
    linarith only [a',b',(abs_le.mp y).2,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) d.le]
  have a' : (chain (sizes 1 a):ℝ)+positives a=M := by exact_mod_cast (exact_chain a).trans f
  linarith only [a',z,b]

end

end HP3D.Profile.Runs.Skew
