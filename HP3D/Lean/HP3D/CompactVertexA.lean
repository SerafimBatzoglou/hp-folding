module

public import HP3D.CompactScanBands
public import HP3D.CompactVertexAMatrix
public import HP3D.CompactVertexASlope
public import HP3D.CompactVertexAPair

/-! Nonnegativity of the full small-match expression on the first band. The score identity remains explicit. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace VertexA
open Local.Batch.Quotient (observe)
open HP3D.Profile.Compact.Scan (Kernel realize)

def D (z : ℕ → ℝ) : Kernel :=
  realize (VertexAMasses.weight*VertexACube.scale*VertexAPair.factor) VertexAPair.charges z

def L (z : ℕ → ℝ) : Kernel :=
  realize (VertexAMasses.weight*VertexASlope.factor) VertexASlope.slope z

def H (z : ℕ → ℝ) : Kernel :=
  realize VertexAMatrix.denom VertexAMatrix.high z

def expansion (z : ℕ → ℝ) :=
  let p := Scan.simplexPlus z (187/1000)
  let C := Scan.Cube.baseValue 11 p VertexACube.scale VertexACube.base
  Scan.estimate 11 p (Scan.dev z) C (D z) (L z) (H z)

theorem meets {P : ArcId → ℝ} (f : Flow P)
    (t : Middle.Input (col P) (41/250) (187/1000)) (u : col P 4 ≤ 1/200) :
    0 ≤ expansion (col P) :=
  Scan.apply_table Scan.tableA f t (by norm_num) u
    (A:=Scan.Cube.reward 11 (Scan.simplexPlus (col P) (187/1000)) VertexACube.scale VertexACube.gains)
    (D:=D (col P)) (L:=L (col P)) (H:=H (col P))
    (base:=Scan.Cube.baseValue 11 (Scan.simplexPlus (col P) (187/1000)) VertexACube.scale VertexACube.base)
    ⟨VertexAMatrix.lower f t u,VertexASlope.lower f t u,VertexAPair.lower f t u,
     VertexACube.cubic f t u⟩

def Transfer := ∀ P : ArcId → ℝ, Flow P → Middle.Input (col P) (41/250) (187/1000) →
  expansion (col P) ≤ Six.gap Six.planA true (col P)

theorem linked (v : Transfer) : Scan.bandA.link := by
  intro P f _ _ t u
  change Middle.Input (col P) (164/1000) (187/1000) at t
  rw [show (164:ℝ)/1000 = 41/250 by norm_num] at t
  exact ⟨D (col P),L (col P),H (col P),VertexAMatrix.lower f t u,VertexASlope.lower f t u,
    VertexAPair.lower f t u,v P f t⟩

end VertexA
end
end HP3D.Profile.Compact
