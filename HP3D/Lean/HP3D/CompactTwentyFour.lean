module

public import HP3D.CompactReprice

/-! Select twenty-four positive terms after reserving losses at an unmatched rate of 73/500. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Cubic
open Reprice Credits

def rows : List Row := [
  (7540,[29,33,315]),(7540,[29,41,325]),(7540,[29,315,319]),(7540,[39,315,327]),
  (4708,[29,316,319]),(4708,[39,316,327]),(4708,[30,33,315]),(4708,[30,41,325]),
  (9000,[26,41,350]),(9000,[26,313]),(9000,[27,312]),(2000,[29,32,315]),
  (2000,[29,315,318]),(5000,[29,319,346]),(9000,[29,319,347]),(2000,[32,42,328]),
  (5000,[33,60,315]),(9000,[33,61,315]),(5000,[39,327,346]),(9000,[39,327,347]),
  (5000,[41,60,325]),(9000,[41,61,325]),(2000,[42,318,328]),(9000,[64,312,327])]

set_option maxHeartbeats 6000000 in
theorem pick : ((savingsAt 73).filter fun r => rows.contains r) = rows ∧
    ((savingsAt 73).all fun r => decide (0≤r.1)) := by decide +kernel

def scan (z : ℕ → ℝ) (i j : ℕ) :=
  9/4*z (i+26)*(z (j+27)+z (i+41)*z (j+64)) +
  1/2*z (i+32)*(z (i+29)*z (j+29)+z (i+42)*z (j+42)) +
  (z (i+33)*z (j+29)+z (i+41)*z (j+39)) *
    ((7540*z (i+29)+4708*z (i+30)+5000*z (i+60)+9000*z (i+61))/4000)

theorem values (z : ℕ → ℝ) : sum z rows / 4000 = scan z 0 286 + scan z 286 0 := by
  norm_num [sum,rows,term,scan]
  ring

theorem kept {p : ArcId → ℝ} (h : Flow p) (cap : 500*col p 1 ≤ 73) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      (scan (col p) 0 286 + scan (col p) 286 0) ≤ score (col p) := by
  have t := part h (a:=73) (by exact_mod_cast cap) (fun r => rows.contains r) pick.2
  rw [pick.1,values] at t
  exact t

structure SlotsAt (z : ℕ → ℝ) (o : ℕ) extends Clearance z o where
  step : z (o+61) ≤ z (o+64) + z (o+27) - (z 2 + z 4 - z 3)
  right : z 2 + z 4 - z 3 ≤ z (o+32)
  tail : z (o+61) ≤ z (o+42)
  split : z (o+29) ≤ z (o+30) + z (o+60) + z (o+61)

open Slots in
theorem slots {p : ArcId → ℝ} (h : Flow p) :
    SlotsAt (col p) 0 ∧ SlotsAt (col p) 286 := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := Slots.checked
  refine ⟨⟨h.clearance.1,?_,?_,?_,?_⟩,⟨h.clearance.2,?_,?_,?_,?_⟩⟩
  · have t := Dual.Bound.sound a h
    norm_num [stepL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound b h
    norm_num [rightL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound c h
    norm_num [tailL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound d h
    norm_num [splitL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound e h
    norm_num [stepR,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound f h
    norm_num [rightR,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound g h
    norm_num [tailR,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound i h
    norm_num [splitR,Dual.amount] at t ⊢
    linarith only [t]

end Cubic

end
end HP3D.Profile.Compact
