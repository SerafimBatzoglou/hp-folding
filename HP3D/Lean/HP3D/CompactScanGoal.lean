module

public import HP3D.CompactScanBands
public import HP3D.CompactSidesGoal

/-! Separate the six outstanding small-match links from the larger-match comparison. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

structure Links : Prop where
  a : bandA.link
  c : bandC.link
  d : bandD.link
  e : bandE.link
  f : bandF.link
  g : bandG.link

theorem covered (r : Links) {P : ArcId → ℝ} (f : Flow P)
    (d : DomainLeft (observe (col P))) (q : Clear.Interior (observe (col P)))
    (u : col P 4 ≤ 1/200) (g : col P 2 < 187/1000 ∨ 335/1000 < col P 2) :
    (observe (col P)).target ≤ score (col P) := by
  rcases g with a|c
  · exact Band.compare r.a f d q q.lower.le a.le u
  have l : 325/1000 ≤ col P 2 := by linarith only [c]
  rcases le_total (col P 2) (350/1000) with b|l'
  · exact Band.compare r.c f d q l b u
  rcases le_total (col P 2) (400/1000) with b|l
  · exact Band.compare r.d f d q l' b u
  rcases le_total (col P 2) (470/1000) with b|l'
  · exact Band.compare r.e f d q l b u
  rcases le_total (col P 2) (550/1000) with b|l
  · exact Band.compare r.f f d q l' b u
  exact Band.compare r.g f d q l q.upper.le u

def Remaining := ∀ P : ArcId → ℝ, Flow P → DomainLeft (observe (col P)) →
  1/200 < col P 4 → col P 4 < 1/20 → Clear.Interior (observe (col P)) →
  (col P 2 < 187/1000 ∨ 335/1000 < col P 2) →
  (observe (col P)).target ≤ score (col P)

theorem residual (s : Links) (r : Remaining) : Sides.Remaining := by
  intro P f d v q g
  rcases lt_or_ge (1/200) (col P 4) with l|l
  · exact r P f d l v q g
  exact covered s f d q l g

theorem after_tables (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (t : Links) (r : Remaining) : ThreeQuarters :=
  Sides.after_sides s p w (residual t r)

end Scan

end
end HP3D.Profile.Compact
