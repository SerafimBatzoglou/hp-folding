module

public import HP3D.CompactSixLower
public import HP3D.CompactJointG

/-! Instantiate all the tangent parameters and certify both scans on each band. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

open Local.Batch.Quotient (observe)

def Guarantees (P : Plan) := ∀ {p : ArcId → ℝ}, Flow p →
  Adjusted.Original (observe (col p)) → P.a ≤ col p 2 → col p 2 ≤ P.b →
  col p 4 ≤ 1/20 → valid P (col p) 0 286 ∧ valid P (col p) 286 0

theorem certified {P : Plan} (R : Ready P) (G : Guarantees P) {p : ArcId → ℝ}
    (h : Flow p) (d : DomainLeft (observe (col p))) (q : Clear.Interior (observe (col p)))
    (l : P.a ≤ col p 2) (b : col p 2 ≤ P.b) (v : col p 4 ≤ 1/20) (full : Bool) :
    gap P full (col p) ≤ score (col p)-(observe (col p)).target := by
  obtain ⟨a,c⟩ := G h q.short l b v
  exact band h full R l b v d.longs.le a c

def planA : Plan :=
  ⟨164/1000,187/1000,29/40,120/1000,1/8,1/10,130/1000,7/50,Joint.BandA.terms⟩

theorem readyA : Ready planA := by constructor <;> norm_num [planA]

theorem estimatesA : Guarantees planA := by
  intro p h q l b v
  norm_num [planA] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandA.left t (PlaneA.proved h)
  have c := Joint.BandA.right t (PlaneB.proved h)
  norm_num [valid,planA]
  exact ⟨a,c⟩

def planB : Plan :=
  ⟨187/1000,205/1000,29/40,120/1000,1/8,1/10,130/1000,7/50,Joint.BandB.terms⟩

theorem readyB : Ready planB := by constructor <;> norm_num [planB]

theorem estimatesB : Guarantees planB := by
  intro p h q l b v
  norm_num [planB] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandB.left t (PlaneA.proved h)
  have c := Joint.BandB.right t (PlaneB.proved h)
  norm_num [valid,planB]
  exact ⟨a,c⟩

def planC : Plan :=
  ⟨325/1000,350/1000,27/50,235/1000,1/5,3/20,185/1000,1/4,Joint.BandC.terms⟩

theorem readyC : Ready planC := by constructor <;> norm_num [planC]

theorem estimatesC : Guarantees planC := by
  intro p h q l b v
  norm_num [planC] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandC.left t (PlaneA.proved h)
  have c := Joint.BandC.right t (PlaneB.proved h)
  norm_num [valid,planC]
  exact ⟨a,c⟩

def planD : Plan :=
  ⟨350/1000,400/1000,27/50,260/1000,1/5,3/20,210/1000,1/4,Joint.BandD.terms⟩

theorem readyD : Ready planD := by constructor <;> norm_num [planD]

theorem estimatesD : Guarantees planD := by
  intro p h q l b v
  norm_num [planD] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandD.left t (PlaneA.proved h)
  have c := Joint.BandD.right t (PlaneB.proved h)
  norm_num [valid,planD]
  exact ⟨a,c⟩

def planE : Plan :=
  ⟨400/1000,470/1000,19/50,310/1000,1/5,3/20,260/1000,1/4,Joint.BandE.terms⟩

theorem readyE : Ready planE := by constructor <;> norm_num [planE]

theorem estimatesE : Guarantees planE := by
  intro p h q l b v
  norm_num [planE] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandE.left t (PlaneA.proved h)
  have c := Joint.BandE.right t (PlaneB.proved h)
  norm_num [valid,planE]
  exact ⟨a,c⟩

def planF : Plan :=
  ⟨470/1000,550/1000,19/50,380/1000,1/5,3/20,330/1000,1/4,Joint.BandF.terms⟩

theorem readyF : Ready planF := by constructor <;> norm_num [planF]

theorem estimatesF : Guarantees planF := by
  intro p h q l b v
  norm_num [planF] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandF.left t (PlaneA.proved h)
  have c := Joint.BandF.right t (PlaneB.proved h)
  norm_num [valid,planF]
  exact ⟨a,c⟩

def planG : Plan :=
  ⟨550/1000,612/1000,19/50,460/1000,1/5,3/20,410/1000,1/4,Joint.BandG.terms⟩

theorem readyG : Ready planG := by constructor <;> norm_num [planG]

theorem estimatesG : Guarantees planG := by
  intro p h q l b v
  norm_num [planG] at l b
  have t := Joint.input h q l b v
  have a := Joint.BandG.left t (PlaneA.proved h)
  have c := Joint.BandG.right t (PlaneB.proved h)
  norm_num [valid,planG]
  exact ⟨a,c⟩

end Six

end
end HP3D.Profile.Compact
