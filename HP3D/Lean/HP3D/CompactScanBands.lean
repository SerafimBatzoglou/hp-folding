module

public import HP3D.CompactScanTables
public import HP3D.CompactVertexGNonneg
public import HP3D.CompactSixPlans

/-! Use all six cubic proofs and certified prices. Keep the precise link to the sheet polynomial explicit. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

open Local.Batch.Quotient (observe)

structure Band (n : ℕ) where
  plan : Six.Plan
  data : Table n
  scale : ℕ
  terms : HP3D.Wide.Tensor.Table
  gain : Gain
  ready : Six.Ready plan
  guarantees : Six.Guarantees plan
  pos : 0 < plan.b
  cubic : ∀ {P : ArcId → ℝ}, Flow P → Middle.Input (col P) plan.a plan.b →
    col P 4 ≤ 1/200 →
    let p := simplexPlus (col P) plan.b
    0 ≤ Cube.baseValue n p scale terms + triangle n p (Cube.reward n p scale gain)

def bandA : Band 11 where
  plan := Six.planA
  data := tableA
  scale := VertexACube.scale
  terms := VertexACube.base
  gain := VertexACube.gains
  ready := Six.readyA
  guarantees := Six.estimatesA
  pos := by norm_num [Six.planA]
  cubic := by
    rw [show Six.planA.a = 41/250 by norm_num [Six.planA],
        show Six.planA.b = 187/1000 by norm_num [Six.planA]]
    exact VertexACube.cubic

def bandC : Band 10 where
  plan := Six.planC
  data := tableC
  scale := VertexCCube.scale
  terms := VertexCCube.base
  gain := VertexCCube.gains
  ready := Six.readyC
  guarantees := Six.estimatesC
  pos := by norm_num [Six.planC]
  cubic := by
    rw [show Six.planC.a = 13/40 by norm_num [Six.planC],
        show Six.planC.b = 7/20 by norm_num [Six.planC]]
    exact VertexCCube.cubic

def bandD : Band 10 where
  plan := Six.planD
  data := tableD
  scale := VertexDCube.scale
  terms := VertexDCube.base
  gain := VertexDCube.gains
  ready := Six.readyD
  guarantees := Six.estimatesD
  pos := by norm_num [Six.planD]
  cubic := by
    rw [show Six.planD.a = 7/20 by norm_num [Six.planD],
        show Six.planD.b = 2/5 by norm_num [Six.planD]]
    exact VertexDCube.cubic

def bandE : Band 10 where
  plan := Six.planE
  data := tableE
  scale := VertexECube.scale
  terms := VertexECube.base
  gain := VertexECube.gains
  ready := Six.readyE
  guarantees := Six.estimatesE
  pos := by norm_num [Six.planE]
  cubic := by
    rw [show Six.planE.a = 2/5 by norm_num [Six.planE],
        show Six.planE.b = 47/100 by norm_num [Six.planE]]
    exact VertexECube.cubic

def bandF : Band 10 where
  plan := Six.planF
  data := tableF
  scale := VertexFCube.scale
  terms := VertexFCube.base
  gain := VertexFCube.gains
  ready := Six.readyF
  guarantees := Six.estimatesF
  pos := by norm_num [Six.planF]
  cubic := by
    rw [show Six.planF.a = 47/100 by norm_num [Six.planF],
        show Six.planF.b = 11/20 by norm_num [Six.planF]]
    exact VertexFCube.cubic

def bandG : Band 10 where
  plan := Six.planG
  data := tableG
  scale := VertexGCube.scale
  terms := VertexGCube.base
  gain := VertexGCube.gains
  ready := Six.readyG
  guarantees := Six.estimatesG
  pos := by norm_num [Six.planG]
  cubic := by
    rw [show Six.planG.a = 11/20 by norm_num [Six.planG],
        show Six.planG.b = 153/250 by norm_num [Six.planG]]
    exact VertexGCube.cubic

variable {n : ℕ}

def Band.link (B : Band n) :=
  ∀ P : ArcId → ℝ, Flow P → DomainLeft (observe (col P)) →
  Clear.Interior (observe (col P)) → Middle.Input (col P) B.plan.a B.plan.b →
  col P 4 ≤ 1/200 →
  let z := col P
  let p := simplexPlus z B.plan.b
  let A := Cube.reward n p B.scale B.gain
  let C := Cube.baseValue n p B.scale B.terms
  ∃ D L H : Kernel,
    (∀ k < 21, ∀ l < 21,
      unitPrice 1000000000000 B.data.grid k l ≤ signedMatrix (sym H) k l) ∧
    (∀ i < 10, ∀ r, contract 10 p (priceB B.data.B r i) ≤ contract 15 (vertex r) (L i)) ∧
    (∀ i < n, ∀ j < n, i ≤ j → A i j ≤ D i j + contract 15 (dev z) (priceC B.data.C i j)) ∧
    estimate n p (dev z) C D L H ≤ Six.gap B.plan true z

theorem Band.compare {B : Band n} (r : B.link) {P : ArcId → ℝ} (f : Flow P)
    (d : DomainLeft (observe (col P))) (q : Clear.Interior (observe (col P)))
    (a : B.plan.a ≤ col P 2) (b : col P 2 ≤ B.plan.b) (u : col P 4 ≤ 1/200) :
    (observe (col P)).target ≤ score (col P) := by
  have v : col P 4 ≤ 1/20 := le_trans u (by norm_num)
  have t := Middle.input f q.short a b q.long v
  obtain ⟨D,L,H,x,y,z,w⟩ := r P f d q t u
  have c := apply_table B.data f t B.pos u (A:=Cube.reward n (simplexPlus (col P) B.plan.b)
    B.scale B.gain) (base:=Cube.baseValue n (simplexPlus (col P) B.plan.b) B.scale B.terms)
    (H:=H) (L:=L) (D:=D) ⟨x,y,z,B.cubic f t u⟩
  exact sub_nonneg.mp ((c.trans w).trans (Six.certified B.ready B.guarantees f d q a b v true))

end Scan

end
end HP3D.Profile.Compact
