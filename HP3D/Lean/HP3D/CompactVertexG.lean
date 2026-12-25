module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexGMatrix
public import HP3D.CompactVertexGSlope
public import HP3D.CompactVertexGPair

/-! Nonnegativity of the full small-match expression on band G. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexG
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexGMasses.weight*VertexGCube.scale*VertexGPair.factor) VertexGPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexGMasses.weight*VertexGSlope.factor) VertexGSlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexGMatrix.denom VertexGMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (153/250)
  let C := Scan.Cube.baseValue 10 p VertexGCube.scale VertexGCube.base
  Scan.estimate 10 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (11/20) (153/250)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableG f t (by norm_num) u
    (A:=Scan.Cube.reward 10 (Scan.simplexPlus (col P) (153/250)) VertexGCube.scale VertexGCube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 10 (Scan.simplexPlus (col P) (153/250)) VertexGCube.scale VertexGCube.base)
    ⟨VertexGMatrix.lower f t u,VertexGSlope.lower f t u,VertexGPair.lower f t u,
     VertexGCube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (11/20) (153/250) →
  expansion (col P) ≤ Six.gap Six.planG true (col P)

theorem linked (v : Transfer) : Scan.bandG.link := by
  unfold Scan.Band.link
  rw [show Scan.bandG.plan.a = 11/20 by norm_num [Scan.bandG,Six.planG],
    show Scan.bandG.plan.b = 153/250 by norm_num [Scan.bandG,Six.planG]]
  intro P f _ _ t u
  exact ⟨D (col P),L (col P),H (col P),VertexGMatrix.lower f t u,VertexGSlope.lower f t u,
    VertexGPair.lower f t u,v P f t⟩

end VertexG
end
end HP3D.Profile.Compact
