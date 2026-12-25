module

public import HP3D.CompactClearCore

/-! A common cubic lower bound for the middle gap range. Both clearance prices include overlap. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Local.Batch.Quotient (observe)

def side (z : ℕ → ℝ) (i j : ℕ) (a b θ x τ : ℝ) :=
  core z i j a b + extra z i j τ + near z i j a (19/20-b) x +
    5/4*z (i+44)*z (j+73) + small z i j b θ

theorem side_lower {z : ℕ → ℝ} {i j : ℕ} {a b θ X τ : ℝ}
    (p : ∀ k, 0 ≤ z k) (r : Range (observe z)) (d : Four.Data z i) (e : Four.Data z j)
    (c : Data z i) (f : Data z j)
    (u : Paired.Data z i) (w : Paired.Data z j) (s : Slot.Data z i) (t : Slot.Data z j)
    (l : Merge.Counts z i j) (q : Merge.Counts z j i) (x : Slot.End z i j) (y : Slot.End z j i)
    (n : z 1 = z (i+29)+z (i+26)) (an : 0 ≤ a) (ag : a ≤ z 2) (bg : z 2 ≤ b)
    (bn : b ≤ 19/20) (v : z 4 ≤ 1/20) (xx : X ≤ z 1) (k : 0 ≤ θ) :
    side z i j a b θ X τ ≤ raw z i j :=
  add_le_add (add_le_add (add_le_add (add_le_add
    (core_price p r d u s t l q x y n (by linarith only [ag,p 4]) bg v) (extra_price τ p d u w s t l))
    (price p s t c f w q an ag xx (sub_nonneg.mpr bn) (by linarith only [bg,v])))
    (mul_le_mul_of_nonneg_left e.four (mul_nonneg (by norm_num) (p _))))
    (small_lower p r d w t x c bg v k)

def gap (z : ℕ → ℝ) (a b θ X τ : ℝ) :=
  let t := z 2+z 4-z 3
  (observe z).base - (9*z 1-Run.discount z)*(z 2+z 4) +
    (19/50*t-361/5000)*(z 29*z 29+z 29*z 315+z 315*z 315) +
    side z 0 286 a b θ X τ + side z 286 0 a b θ X τ

theorem band {p : ArcId → ℝ} (h : Flow p) {l b θ X τ : ℝ}
    (xx : X ≤ col p 1) (w : col p 4 ≤ 1/20)
    (l0 : 0 ≤ l) (lg : l ≤ col p 2) (bg : col p 2 ≤ b) (b1 : b ≤ 19/20) (k : 0 ≤ θ) :
    gap (col p) l b θ X τ ≤ score (col p)-(observe (col p)).target := by
  have d := Four.fourleft h
  have e := Four.fourright h
  have i₀ := clearleft h
  have j₀ := clearright h
  have u := Paired.pairedleft h
  have o := Paired.pairedright h
  have s := Slot.slotleft h
  have t := Slot.slotright h
  have a := Merge.forward h
  have c := Merge.reverse h
  have pos := fun j => (h.unit j).1
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨n,m,_,_,r,q⟩ := Run.identities h
  have x := Slot.ends pos a s n i r
  have y := Slot.ends pos c t m j q
  have z : 0 ≤ col p 2+col p 4-col p 3 := by
    have g : col p 1+col p 3 ≤ col p 2 := h.range.blocks
    linarith only [g,pos 1,pos 4]
  have A := side_lower (τ:=τ) pos h.range d e i₀ j₀ u o s t a c x y n l0 lg bg b1 w xx k
  have B := side_lower (τ:=τ) pos h.range e d j₀ i₀ o u t s c a y x m l0 lg bg b1 w xx k
  have C := Merge.tangent z a.right c.right (pos 29) (pos 315)
  have D := kept h
  unfold Merge.squares at D
  dsimp only [gap,Stats.base,observe]
  norm_num at C
  linarith only [A,B,C,D]

end Clear

end
end HP3D.Profile.Compact
