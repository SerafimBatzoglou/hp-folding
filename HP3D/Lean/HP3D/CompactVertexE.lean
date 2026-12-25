module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexEMatrix
public import HP3D.CompactVertexESlope
public import HP3D.CompactVertexEPair

/-! Nonnegativity of the full small-match expression on band E. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexE
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexEMasses.weight*VertexECube.scale*VertexEPair.factor) VertexEPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexEMasses.weight*VertexESlope.factor) VertexESlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexEMatrix.denom VertexEMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (47/100)
  let C := Scan.Cube.baseValue 10 p VertexECube.scale VertexECube.base
  Scan.estimate 10 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (2/5) (47/100)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableE f t (by norm_num) u
    (A:=Scan.Cube.reward 10 (Scan.simplexPlus (col P) (47/100)) VertexECube.scale VertexECube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 10 (Scan.simplexPlus (col P) (47/100)) VertexECube.scale VertexECube.base)
    ⟨VertexEMatrix.lower f t u,VertexESlope.lower f t u,VertexEPair.lower f t u,
     VertexECube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (2/5) (47/100) →
  expansion (col P) ≤ Six.gap Six.planE true (col P)

theorem linked (v : Transfer) : Scan.bandE.link := by
  unfold Scan.Band.link
  rw [show Scan.bandE.plan.a = 2/5 by norm_num [Scan.bandE,Six.planE],
    show Scan.bandE.plan.b = 47/100 by norm_num [Scan.bandE,Six.planE]]
  intro P f _ _ t u
  exact ⟨D (col P),L (col P),H (col P),VertexEMatrix.lower f t u,VertexESlope.lower f t u,
    VertexEPair.lower f t u,v P f t⟩

end VertexE
end
end HP3D.Profile.Compact
