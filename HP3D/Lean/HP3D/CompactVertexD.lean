module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexDMatrix
public import HP3D.CompactVertexDSlope
public import HP3D.CompactVertexDPair

/-! Nonnegativity of the full small-match expression on band D. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexD
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexDMasses.weight*VertexDCube.scale*VertexDPair.factor) VertexDPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexDMasses.weight*VertexDSlope.factor) VertexDSlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexDMatrix.denom VertexDMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (2/5)
  let C := Scan.Cube.baseValue 10 p VertexDCube.scale VertexDCube.base
  Scan.estimate 10 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (7/20) (2/5)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableD f t (by norm_num) u
    (A:=Scan.Cube.reward 10 (Scan.simplexPlus (col P) (2/5)) VertexDCube.scale VertexDCube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 10 (Scan.simplexPlus (col P) (2/5)) VertexDCube.scale VertexDCube.base)
    ⟨VertexDMatrix.lower f t u,VertexDSlope.lower f t u,VertexDPair.lower f t u,
     VertexDCube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (7/20) (2/5) →
  expansion (col P) ≤ Six.gap Six.planD true (col P)

theorem linked (v : Transfer) : Scan.bandD.link := by
  unfold Scan.Band.link
  rw [show Scan.bandD.plan.a = 7/20 by norm_num [Scan.bandD,Six.planD],
    show Scan.bandD.plan.b = 2/5 by norm_num [Scan.bandD,Six.planD]]
  intro P f _ _ t u
  exact ⟨D (col P),L (col P),H (col P),VertexDMatrix.lower f t u,VertexDSlope.lower f t u,
    VertexDPair.lower f t u,v P f t⟩

end VertexD
end
end HP3D.Profile.Compact
