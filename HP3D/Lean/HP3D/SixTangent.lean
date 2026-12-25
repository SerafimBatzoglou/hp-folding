module

public import HP3D.SixChance

/-! The transverse tangent is paid by the five independent pair probabilities plus an explicit tolerance per column. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

def energy (q m : ℝ) := 2*q*q + q*m + 2*m*m

theorem support (q m u v : ℝ) :
    tangent u v 1 q m ≤ energy q m := by
  unfold tangent energy
  linarith only [sq_nonneg (64*q-u),sq_nonneg (64*m-v),sq_nonneg (64*q-u+(64*m-v))]

theorem tolerance {q m x y u v d n : ℝ} (a : x ≤ (q+4*d)*n) (b : y ≤ (m+4*d)*n)
    (l : 0 ≤ u) (r : 0 ≤ v) (h : 0 ≤ n) :
    tangent u v n x y ≤ (energy q m + 5*(u+v)*d/16)*n := by
  have e := mul_le_mul_of_nonneg_right (support q m u v) h
  have g := mul_le_mul_of_nonneg_left a (show 0 ≤ 4*u+v by positivity)
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ 4*v+u by positivity)
  unfold tangent at e ⊢
  linarith only [e,g,k]

variable {t : Sample} {δ : ℝ} {ρ : Bool → ℝ} {p : Panel t}

def joint (ρ : Bool → ℝ) (δ : ℝ) := energy (lowerRate (ρ false) δ) (lowerRate (ρ true) δ)
def extra (u v : ℕ) (δ : ℝ) := 5*((u:ℝ)+v)*δ/16

theorem joint_bounds (g : ∀ f, Accurate t f (ρ f) δ) :
    0 ≤ joint ρ δ ∧ joint ρ δ ≤ 5 := by
  have l (f : Bool) : 0 ≤ lowerRate (ρ f) δ := le_max_left _ _
  have r (f : Bool) : lowerRate (ρ f) δ ≤ 1 := max_le zero_le_one
    (by linarith only [(g f).le,(g f).tol])
  unfold joint energy
  constructor
  · have := l true
    have := l false
    positivity
  have b (i j : Bool) := mul_le_mul (r i) (r j) (l j) zero_le_one
  linarith only [b false false,b false true,b true true]

theorem covers (g : ∀ f, Accurate t f (ρ f) δ)
    (h : Prepared p) (long : t.span ≤ p.len) (u v : ℕ) :
    reserve u v p.line.chunks ≤ (joint ρ δ + extra u v δ)*p.line.len := by
  have a := (g false).upper h long
  have b := (g true).upper h long
  rw [proxy_sum,ite_eq_right Bool.false_ne_true] at a
  rw [proxy_sum,ite_eq_left rfl] at b
  rw [Accounts.reserve,← Line.length]
  exact tolerance a b (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
