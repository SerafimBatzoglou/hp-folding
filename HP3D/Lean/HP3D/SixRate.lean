module

public import HP3D.SixChoose

/-! Recover the rate from the panel incomes with an explicit allowance for trimming both ends of every row. -/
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

variable {δ V : ℝ}

theorem Setup.payment (h : Setup F f B L P W w s b) {p : Price}
    (reg : ∀ i l, i+l ≤ t.len → t.span ≤ l →
      |income p (t.partWord i l) - l*V| ≤ δ*l) :
    t.n * (L:ℝ) * (V-δ) ≤ Prism.payments F p := by
  have g (i : Fin t.n) : (L:ℝ)*(V-δ) ≤ income p (input (F.panel i)) := by
    have e := (F.panel i).fits
    rw [h.length] at e
    have k := (abs_le.mp (reg _ _ e h.scale.long)).1
    rw [input,h.length]
    linarith only [k]
  rw [mul_assoc]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Prism.payments] using
    sum_le_sum (s:=univ) fun i _ => g i

def coefficient (V K : ℝ) := 1+20*|V|+6*K

theorem recover {K : ℝ} (k : 0 ≤ K) (e : t.len=2*(t.n*B)) (l : L+2*P=B)
    (_a : 0 < δ) (g : 10 ≤ δ*t.n) (p : (P:ℝ) ≤ 10*δ*B)
    (u : 2*(t.n*(L:ℝ)*(V-δ)) ≤ value t.n t.block + K*noise t.n P B δ) :
    V ≤ t.score + δ*coefficient V K := by
  have m := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) t.n)
  have h : noise t.n P B δ ≤ 12*δ*t.n*B := by
    unfold noise
    linarith only [m,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) B),
      Nat.cast_nonneg (α:=ℝ) B]
  have q := mul_le_mul_of_nonneg_right m (abs_nonneg V)
  have r := mul_le_mul_of_nonneg_left (le_abs_self V) (show 0 ≤ (t.n:ℝ)*P by positivity)
  have i : (L:ℝ)=B-2*(P:ℝ) := by
    have x : (L:ℝ)+2*P=B := by exact_mod_cast l
    linarith only [x]
  rw [← sub_le_iff_le_add,Sample.score,le_div_iff₀ t.len_pos,e]
  push_cast
  rw [i] at u
  unfold coefficient
  linarith only [u,mul_le_mul_of_nonneg_left h k,q,r,show 0 ≤ δ*t.n*P by positivity]

end Sweep
end

end Tiles

end HP3D.Profile.Runs
