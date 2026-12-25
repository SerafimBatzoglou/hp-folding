module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexFMatrix
public import HP3D.CompactVertexFSlope
public import HP3D.CompactVertexFPair

/-! Nonnegativity of the full small-match expression on band F. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexF
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexFMasses.weight*VertexFCube.scale*VertexFPair.factor) VertexFPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexFMasses.weight*VertexFSlope.factor) VertexFSlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexFMatrix.denom VertexFMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (11/20)
  let C := Scan.Cube.baseValue 10 p VertexFCube.scale VertexFCube.base
  Scan.estimate 10 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (47/100) (11/20)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableF f t (by norm_num) u
    (A:=Scan.Cube.reward 10 (Scan.simplexPlus (col P) (11/20)) VertexFCube.scale VertexFCube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 10 (Scan.simplexPlus (col P) (11/20)) VertexFCube.scale VertexFCube.base)
    ⟨VertexFMatrix.lower f t u,VertexFSlope.lower f t u,VertexFPair.lower f t u,
     VertexFCube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (47/100) (11/20) →
  expansion (col P) ≤ Six.gap Six.planF true (col P)

theorem linked (v : Transfer) : Scan.bandF.link := by
  unfold Scan.Band.link
  rw [show Scan.bandF.plan.a = 47/100 by norm_num [Scan.bandF,Six.planF],
    show Scan.bandF.plan.b = 11/20 by norm_num [Scan.bandF,Six.planF]]
  intro P f _ _ t u
  exact ⟨D (col P),L (col P),H (col P),VertexFMatrix.lower f t u,VertexFSlope.lower f t u,
    VertexFPair.lower f t u,v P f t⟩

end VertexF
end
end HP3D.Profile.Compact
