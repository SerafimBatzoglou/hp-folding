module

public import HP3D.CompactSixEven

/-! Common score bound for SHORT_SHIFT and SIX_PAYMENTS on any valid interval. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

open Local.Batch.Quotient (observe)

structure Plan where
  a : ℝ
  b : ℝ
  θ : ℝ
  τ : ℝ
  t : ℝ
  s : ℝ
  y : ℝ
  ρ : ℝ
  terms : (ℕ → ℝ) → ℕ → ℕ → Joint.Terms

structure Ready (P : Plan) : Prop where
  first : 0 ≤ P.a
  last : P.b ≤ 19/20
  slope : 0 ≤ P.θ
  lower : 0 ≤ P.ρ
  upper : P.ρ ≤ 1/4

def side (P : Plan) (full : Bool) (z : ℕ → ℝ) (i j w : ℕ) :=
  Clear.core z i j P.a P.b + Clear.extra z i j P.τ +
  Joint.bound z i j P.a (19/20-P.b) (P.terms z i j) +
  5/4*z (i+44)*(if full then z (j+69) else z (j+73)) + Clear.small z i j P.b P.θ +
  additions full z i j w P.t P.s P.y P.b P.ρ

def valid (P : Plan) (z : ℕ → ℝ) (i j : ℕ) :=
  Joint.Valid (P.terms z i j) z i j P.a (19/20-P.b)

theorem side_lower {z : ℕ → ℝ} {i j U V : ℕ} {P : Plan} (full : Bool) (h : Ready P)
    (p : ∀ k, 0 ≤ z k) (r : Range (observe z)) (d : Four.Data z i) (e : Four.Data z j)
    (c : Clear.Data z i) (f : Clear.Data z j)
    (u : Paired.Data z i) (w : Paired.Data z j) (s : Slot.Data z i) (t : Slot.Data z j)
    (l : Merge.Counts z i j) (q : Merge.Counts z j i) (x : Slot.End z i j) (y : Slot.End z j i)
    (n : z 1 = z (i+29)+z (i+26)) (m : z 1 = z (j+29)+z (j+26))
    (ag : P.a ≤ z 2) (bg : z 2 ≤ P.b) (v : z 4 ≤ 1/20) (a : z 1+z 4 ≤ 271/1000)
    (o : z (i+175) ≤ 1) (A : Data z i U) (B : Data z j V) (M : valid P z i j) :
    side P full z i j V ≤ raw z i j U V := by
  have k : (if full then z (j+69) else z (j+73)) ≤ z (j+69) := by
    split
    · exact le_rfl
    exact e.four
  have g : 19/20-P.b ≤ 1-(z 2+z 4) := by linarith only [bg,v]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (Clear.core_price p r d u s t l q x y n (by linarith only [ag,p 4]) bg v)
    (Clear.extra_price P.τ p d u w s t l))
    (Joint.price M p o r c f u w t x q h.first (sub_nonneg.mpr h.last) ag g))
    (mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num) (p _))))
    (Clear.small_lower p r d w t x c bg v h.slope))
    (additions_lower full P.t P.s P.y p r u w A B s l n m x y a bg h.lower h.upper)

def gap (P : Plan) (full : Bool) (z : ℕ → ℝ) :=
  let t := z 2+z 4-z 3
  (observe z).base - (9*z 1-Run.discount z)*(z 2+z 4) +
    (19/50*t-361/5000)*(z 29*z 29+z 29*z 315+z 315*z 315) +
    side P full z 0 286 92 + side P full z 286 0 0

theorem band {p : ArcId → ℝ} (h : Flow p) {P : Plan} (full : Bool) (R : Ready P)
    (lg : P.a ≤ col p 2) (bg : col p 2 ≤ P.b) (w : col p 4 ≤ 1/20)
    (xx : col p 1+col p 4 ≤ 271/1000)
    (L : valid P (col p) 0 286) (H : valid P (col p) 286 0) :
    gap P full (col p) ≤ score (col p)-(observe (col p)).target := by
  have d := Four.fourleft h
  have e := Four.fourright h
  have i₀ := Clear.clearleft h
  have j₀ := Clear.clearright h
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
  have A := side_lower full R pos h.range d e i₀ j₀ u o s t a c x y n m lg bg w xx
    (h.unit _).2 (sixleft h) (sixright h) L
  have B := side_lower full R pos h.range e d j₀ i₀ o u t s c a y x m n lg bg w xx
    (h.unit _).2 (sixright h) (sixleft h) H
  have C := Merge.tangent z a.right c.right (pos 29) (pos 315)
  have D := kept h
  unfold Merge.squares at D
  dsimp only [gap,Stats.base,observe]
  norm_num at C
  linarith only [A,B,C,D]

end Six

end
end HP3D.Profile.Compact
