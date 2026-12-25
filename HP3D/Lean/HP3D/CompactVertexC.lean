module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexCMatrix
public import HP3D.CompactVertexCSlope
public import HP3D.CompactVertexCPair

/-! Nonnegativity of the full small-match expression on band C. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexC
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexCMasses.weight*VertexCCube.scale*VertexCPair.factor) VertexCPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexCMasses.weight*VertexCSlope.factor) VertexCSlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexCMatrix.denom VertexCMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (7/20)
  let C := Scan.Cube.baseValue 10 p VertexCCube.scale VertexCCube.base
  Scan.estimate 10 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (13/40) (7/20)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableC f t (by norm_num) u
    (A:=Scan.Cube.reward 10 (Scan.simplexPlus (col P) (7/20)) VertexCCube.scale VertexCCube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 10 (Scan.simplexPlus (col P) (7/20)) VertexCCube.scale VertexCCube.base)
    ⟨VertexCMatrix.lower f t u,VertexCSlope.lower f t u,VertexCPair.lower f t u,
     VertexCCube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (13/40) (7/20) →
  expansion (col P) ≤ Six.gap Six.planC true (col P)

theorem linked (v : Transfer) : Scan.bandC.link := by
  unfold Scan.Band.link
  rw [show Scan.bandC.plan.a = 13/40 by norm_num [Scan.bandC,Six.planC],
    show Scan.bandC.plan.b = 7/20 by norm_num [Scan.bandC,Six.planC]]
  intro P f _ _ t u
  exact ⟨D (col P),L (col P),H (col P),VertexCMatrix.lower f t u,VertexCSlope.lower f t u,
    VertexCPair.lower f t u,v P f t⟩

end VertexC
end
end HP3D.Profile.Compact
