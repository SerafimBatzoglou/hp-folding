module

public import HP3D.SixMargins

/-! One uniform error expression for the whole face. Its coefficient can depend on the chosen bid, independently of the sample. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

def noise (n P B : ℕ) (δ : ℝ) := (n:ℝ)*P+B+δ*n*B
def factor (u v r m : ℕ) := 100 + 138*((r:ℝ)+m)/1000000 + 5*((u:ℝ)+v)/16

theorem Setup.error_bound (h : Setup F f B L P W w s b)
    {I : Finset (Fin t.n)} (c : I.card+1=t.n) {δ : ℝ} (d : 0 ≤ δ) (u v r m : ℕ) :
    Prism.error F I u v r m s W (bottom f t.n) (top f t.n) δ ≤
      factor u v r m * noise t.n P B δ := by
  let x := noise t.n P B δ
  have p := h.dim
  have n : (t.n:ℝ) ≤ B := by exact_mod_cast (show t.n ≤ B by omega)
  have a : (t.n:ℝ)*P ≤ x := by unfold x noise; linarith only [Nat.cast_nonneg (α:=ℝ) B, show 0 ≤ δ*t.n*B by positivity]
  have y : (B:ℝ) ≤ x := by unfold x noise; linarith only [show 0 ≤ (t.n:ℝ)*P by positivity, show 0 ≤ δ*t.n*B by positivity]
  have z : δ*t.n*B ≤ x := by unfold x noise; linarith only [show 0 ≤ (t.n:ℝ)*P+B by positivity]
  have j : (MaskRows.deficit F I s W:ℝ) ≤ 3*x := by
    have := Nat.cast_le (α:=ℝ) |>.mpr (h.deficit c)
    push_cast at this
    linarith only [a,y,this]
  have g : (∑ i, (missed F f s W i:ℝ)) ≤ 138*x := by
    have := Nat.cast_le (α:=ℝ) |>.mpr h.miss
    push_cast at this
    linarith only [a,y,this]
  have v₁ := mul_le_mul_of_nonneg_left g (show 0 ≤ ((r:ℝ)+m)/1000000 by positivity)
  have v₂ : δ * (MaskRows.size F:ℝ) ≤ x := by
    rw [mul_assoc] at z
    refine le_trans (mul_le_mul_of_nonneg_left ?_ d) z
    exact_mod_cast h.size.2.trans (Nat.mul_le_mul_left _ (show w ≤ B by omega))
  have v₃ := mul_le_mul_of_nonneg_left v₂ (show 0 ≤ 5*((u:ℝ)+v)/16 by positivity)
  have v₄ := mul_le_mul_of_nonneg_left
    (show (L:ℝ) ≤ B by exact_mod_cast (show L ≤ B by omega)) (show 0 ≤ δ*t.n by positivity)
  change (∑ i, (4 + ((r:ℝ)+m)/1000000*missed F f s W i + 56*δ*(F.panel i).len)) +
    5*MaskRows.deficit F I s W + MaskRows.extra u v δ*MaskRows.size F ≤ factor u v r m*x
  simp only [factor,h.length,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,MaskRows.extra]
  linarith only [v₁,v₃,v₄,n,y,z,j,Nat.cast_nonneg (α:=ℝ) B]

end Sweep
end

end Tiles

end HP3D.Profile.Runs
