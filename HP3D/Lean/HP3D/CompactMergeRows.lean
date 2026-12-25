module

public import HP3D.CompactMergeArc

/-! Nineteen additional products for the two scans and their common quadratic tangent. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Merge
open Credits Reprice

def extras : List Row := [
  (7540,[29,41,326]),(4708,[30,41,326]),(5000,[41,60,326]),(9000,[41,61,326]),
  (7540,[40,315,327]),(4708,[40,316,327]),(5000,[40,327,346]),(9000,[40,327,347]),
  (10248,[30,43,328]),(5000,[43,60,328]),(10248,[42,316,329]),(5000,[42,329,346]),
  (4000,[66,68,347]),(4000,[67,68,327,347]),(4000,[61,352,354]),(4000,[41,61,353,354]),
  (2000,[29,29,318,318]),(2000,[29,32,315,318]),(2000,[32,32,315,315])]

def rows := Cubic.rows ++ extras

set_option maxHeartbeats 9000000 in
theorem pick : orderBy precedes ((savingsAt 73).filter fun r => rows.contains r) =
    orderBy precedes rows := by decide +kernel

theorem rearrange (z : ℕ → ℝ) {l r : List Row}
    (eq : orderBy precedes l = orderBy precedes r) : sum z l = sum z r := by
  unfold sum
  rw [← ((reorder precedes l).map (term z)).sum_eq,eq,((reorder precedes r).map (term z)).sum_eq]

def balance (z : ℕ → ℝ) (i : ℕ) :=
  (7540*z (i+29)+4708*z (i+30)+5000*z (i+60)+9000*z (i+61))/4000

def ending (z : ℕ → ℝ) (i j : ℕ) :=
  z (i+43)*z (j+42)*((10248*z (i+30)+5000*z (i+60))/4000)

def singles (z : ℕ → ℝ) (i j : ℕ) :=
  z (j+61)*((z (i+66)+z (j+41)*z (i+67))*z (i+68))

def extra (z : ℕ → ℝ) (i j : ℕ) :=
  z (i+41)*z (j+40)*balance z i + ending z i j + singles z i j

def squares (z : ℕ → ℝ) :=
  (z 29*z 29*(z 318*z 318) + z 29*z 315*(z 32*z 318) + z 315*z 315*(z 32*z 32))/2

theorem values (z : ℕ → ℝ) :
    sum z extras / 4000 = extra z 0 286 + extra z 286 0 + squares z := by
  norm_num [sum,extras,term,extra,balance,ending,singles,squares]
  ring

def scan (z : ℕ → ℝ) (i j : ℕ) :=
  9/4*z (i+26)*(z (j+27)+z (i+41)*z (j+64)) +
  1/2*z (i+32)*(z (i+29)*z (j+29)+z (i+42)*z (j+42)) +
  (z (i+33)*z (j+29)+z (i+41)*(z (j+39)+z (j+40)))*balance z i +
  ending z i j + singles z i j

theorem scan_eq (z : ℕ → ℝ) (i j : ℕ) : scan z i j = Cubic.scan z i j + extra z i j := by
  unfold scan Cubic.scan extra balance
  ring

theorem kept {p : ArcId → ℝ} (h : Flow p) (cap : 500*col p 1 ≤ 73) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      (scan (col p) 0 286 + scan (col p) 286 0 + squares (col p)) ≤ score (col p) := by
  have t := part h (a:=73) (by exact_mod_cast cap) (fun r => rows.contains r) Cubic.pick.2
  rw [rearrange _ pick,rows,Credits.join,add_div,Cubic.values,values] at t
  rw [scan_eq,scan_eq]
  linarith only [t]

end Merge

end
end HP3D.Profile.Compact
