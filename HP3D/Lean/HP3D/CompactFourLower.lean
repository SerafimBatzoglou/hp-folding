module

public import HP3D.CompactFourCore

/-! The common analytic lower bound for FOUR_PRICES and SHARED_STARTS with v between 1/20 and 3/40. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)

def gap (z : ℕ → ℝ) (a b θ : ℝ) :=
  let t := z 2+z 4-z 3
  (observe z).base - (9*z 1-Run.discount z)*(z 2+z 4) +
    (19/50*t-361/5000)*(z 29*z 29+z 29*z 315+z 315*z 315) +
    side z 0 286 a b θ + side z 286 0 a b θ

theorem band {p : ArcId → ℝ} (h : Flow p) {l b θ : ℝ}
    (v : 1/20 ≤ col p 4) (w : col p 4 ≤ 3/40)
    (l0 : 0 ≤ l) (lg : l ≤ col p 2) (bg : col p 2 ≤ b) (b1 : b ≤ 37/40) (k : 0 ≤ θ) :
    gap (col p) (l+1/20) b θ ≤ score (col p)-(observe (col p)).target := by
  have d := fourleft h
  have e := fourright h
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
  have l1 : 0 ≤ l+1/20 := by linarith only [l0]
  have A := side_lower pos h.range d e u o s t a c x y n l1 (add_le_add lg v) bg b1 w k
  have B := side_lower pos h.range e d o u t s c a y x m l1 (add_le_add lg v) bg b1 w k
  have C := Merge.tangent z a.right c.right (pos 29) (pos 315)
  have D := kept h
  unfold Merge.squares at D
  dsimp only [gap,Stats.base,observe]
  norm_num at C
  linarith only [A,B,C,D]

end Four

end
end HP3D.Profile.Compact
