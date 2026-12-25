module

public import HP3D.CompactMiddleI
public import HP3D.CompactSlabsACert
public import HP3D.CompactSlabsBCert
public import HP3D.CompactSlabsCCert
public import HP3D.CompactSlabsDCert
public import HP3D.CompactSlabsECert
public import HP3D.CompactSlabsFCert
public import HP3D.CompactSlabsGCert
public import HP3D.CompactSlabsHCert
public import HP3D.CompactSlabsICert

/-! Remove the certified middle intervals on the original shortfall branch. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Middle
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

theorem covered {p : ArcId → ℝ} (h : Flow p) (q : Clear.Interior (observe (col p)))
    (v : col p 4 ≤ 1/20) (g : 190/1000 ≤ col p 2) (b : col p 2 ≤ 325/1000) :
    (observe (col p)).target ≤ score (col p) := by
  rcases le_total (col p 2) (195/1000) with t|g'
  · exact SlabsA.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (205/1000) with t|g'
  · exact SlabsB.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (230/1000) with t|g'
  · exact SlabsC.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (240/1000) with t|g'
  · exact SlabsD.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (250/1000) with t|g'
  · exact SlabsE.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (270/1000) with t|g'
  · exact SlabsF.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (300/1000) with t|g'
  · exact SlabsG.solved h q v g t
  have g := g'
  rcases le_total (col p 2) (315/1000) with t|g'
  · exact SlabsH.solved h q v g t
  have g := g'
  exact SlabsI.solved h q v g b

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/20 →
  ((Clear.Interior (observe (col p)) ∧
    (col p 2 < 190/1000 ∨ 325/1000 < col p 2)) ∨
    (col p 2 < 204/1000 ∧ (observe (col p)).Region ∧
      (observe (col p)).target ≤ (observe (col p)).offer 32)) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Clear.Remaining := by
  intro p h d v t
  rcases t with q|e
  · rcases lt_or_ge (col p 2) (190/1000) with g|g
    · exact r p h d v (.inl ⟨q,.inl g⟩)
    rcases lt_or_ge (325/1000) (col p 2) with b|b
    · exact r p h d v (.inl ⟨q,.inr b⟩)
    exact covered h q v.le g b
  exact r p h d v (.inr e)

theorem after_middle (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Clear.after_clearance s p w (residual r)

end Middle

end
end HP3D.Profile.Compact
