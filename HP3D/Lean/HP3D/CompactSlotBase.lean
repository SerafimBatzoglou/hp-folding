module

public import HP3D.CompactSlotRows

/-! Expand the signed sheet terms needed in both scans, keeping the run lengths in the loss factors. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Credits

def base : List Row := [
  (-4,[25,29,33,315,315]),(-4,[25,29,41,315,325]),(-4,[25,29,41,315,326]),
  (-8,[25,29,315,315,319]),(-4,[25,30,43,315,328]),(-8,[25,39,315,315,327]),
  (-8,[25,40,315,315,327]),(-8,[25,42,315,316,329]),(18,[26,41,350]),
  (18,[26,313]),(18,[27,312]),(-8,[29,29,33,311,315]),
  (-8,[29,29,41,311,325]),(-8,[29,29,41,311,326]),(-4,[29,29,311,315,319]),
  (-8,[29,29,315,319]),(-4,[29,29,316,319]),(4,[29,29,318,318]),
  (-8,[29,30,43,311,328]),(4,[29,32,315]),(4,[29,32,315,318]),
  (18,[29,33,315]),(-8,[29,33,315,315]),(-4,[29,39,311,315,327]),
  (-8,[29,39,315,327]),(-4,[29,39,316,327]),(-4,[29,40,311,315,327]),
  (-8,[29,40,315,327]),(-4,[29,40,316,327]),(-8,[29,41,315,325]),
  (-8,[29,41,315,326]),(18,[29,41,325]),(18,[29,41,326]),
  (-4,[29,42,311,316,329]),(-12,[29,42,316,329]),(4,[29,315,318]),
  (18,[29,315,319]),(4,[29,316,318]),(10,[29,316,319]),
  (18,[29,317]),(10,[29,319,346]),(18,[29,319,347]),
  (4,[30,32,315]),(10,[30,33,315]),(-4,[30,33,315,315]),
  (-4,[30,41,315,325]),(-4,[30,41,315,326]),(10,[30,41,325]),
  (10,[30,41,326]),(-12,[30,43,315,328]),(24,[30,43,328]),
  (18,[31,315]),(4,[32,32,315,315]),(4,[32,42,328]),
  (10,[33,60,315]),(18,[33,61,315]),(18,[39,315,327]),
  (10,[39,316,327]),(10,[39,327,346]),(18,[39,327,347]),
  (18,[40,315,327]),(10,[40,316,327]),(10,[40,327,346]),
  (18,[40,327,347]),(10,[41,60,325]),(10,[41,60,326]),
  (18,[41,61,325]),(18,[41,61,326]),(8,[41,61,353,354]),
  (24,[42,316,329]),(4,[42,318,328]),(10,[42,329,346]),
  (10,[43,60,328]),(8,[61,352,354]),(18,[64,312,327]),
  (8,[66,68,347]),(8,[67,68,327,347])]

set_option maxHeartbeats 14000000 in
theorem complete : covered (losses ++ base ++ rows) := by
  unfold covered
  decide +kernel

def F (z : ℕ → ℝ) (i j : ℕ) :=
  let n := z (i+29)
  let m := z (j+29)
  let s := z (i+30)
  (18*n + 10*s + 10*z (i+60) + 18*z (i+61) -
    (8*n+4*s)*m - 8*n*n*z (j+25) - 4*n*m*z (i+25))/8

def H (z : ℕ → ℝ) (i j : ℕ) :=
  let n := z (i+29)
  let m := z (j+29)
  let s := z (i+30)
  (24*s+10*z (i+60)-12*s*m-8*s*n*z (j+25)-4*s*m*z (i+25))/8

def block (z : ℕ → ℝ) (i j : ℕ) :=
  9/4*(z (i+26)*(z (j+27)+z (i+41)*z (j+64))+z (i+29)*z (j+31)) +
  1/2*z (i+32)*((z (i+29)+z (i+30))*z (j+29)+z (i+42)*z (j+42)) +
  (z (i+33)*z (j+29)+z (i+41)*(z (j+39)+z (j+40)))*F z i j +
  z (i+43)*z (j+42)*H z i j + Merge.singles z i j

set_option maxHeartbeats 12000000 in
theorem expand (z : ℕ → ℝ) :
    sum z base / 8 = block z 0 286 + block z 286 0 + Merge.squares z := by
  norm_num [sum,base,term,block,F,H,Merge.singles,Merge.squares]
  ring

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      (block (col p) 0 286 + block (col p) 286 0 + Merge.squares (col p)) +
      (paid (col p) 0 286 + paid (col p) 286 0) ≤ score (col p) := by
  have t := retain h complete
  rw [Credits.join,Credits.join,loss_eq] at t
  unfold score
  linarith only [Run.upper h,t,expand (col p),value (col p)]

end Slot

end
end HP3D.Profile.Compact
