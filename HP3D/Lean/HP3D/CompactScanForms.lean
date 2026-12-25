module

public import HP3D.CompactScanTable

/-! The twelve projected affine forms used in the final small-match cubics. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

open Local.Batch.Quotient (observe)

def refPrice (x g M : ℝ) :=
  3*((29380-2926*g-4338*M-4464*x)/5876)/4+1/100000

def projected (l b x g M : ℝ) : ℕ → ℝ
  | 0 => 1-g
  | 1 => g-l
  | 2 => b-g
  | 3 => refPrice x g M-(744-138*g-145*M)/200
  | 4 => refPrice x g M-(720-75*g-112*M)/200
  | 5 => refPrice x g M-(149+50*g-60*x)/50
  | 6 => refPrice x g M-(35+12*g-9*x)/12
  | 7 => refPrice x g M+1/100-543/128*(1-g)-347/256*M
  | 8 => refPrice x g M+1/100-8877/2000+827/200*g+427/200*M
  | 9 => refPrice x g M+1/100-(205+9*g-157*M)/60
  | 10 => refPrice x g M+1/100-(49+6*g-37*M)/15
  | 11 => refPrice x g M+1/100-(311+41*g-216*M)/96
  | _ => 0

theorem group_range {z : ℕ → ℝ} {l b : ℝ} (t : Middle.Input z l b) :
    groups z ≤ z 3 ∧ z 3-groups z ≤ z 4 := by
  unfold groups
  exact ⟨by linarith only [t.first.loss0,t.second.loss0],
    by linarith only [t.first.lossV,t.second.lossV]⟩

theorem projected_nonneg {z : ℕ → ℝ} {l b : ℝ} (t : Middle.Input z l b)
    (u : z 4 ≤ 1/200) (i : ℕ) : 0 ≤ projected l b (z 1) (z 2) (groups z) i := by
  obtain ⟨e,d⟩ := group_range t
  have p := t.pos 4
  unfold projected
  split
  · linarith only [show z 2+z 4 ≤ 1 from t.stats.used,p]
  · exact sub_nonneg.mpr t.lower
  · exact sub_nonneg.mpr t.upper
  · have a := t.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 2 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 34 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 33 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d,t.firstRun,t.otherRun]
  · have a := t.miss 8 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 35 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d]
  · have a := t.miss 36 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d,t.pos 7,t.remainder]
  · have a := t.miss 37 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,u,e,d,t.pos 7,t.remainder]
  · exact le_rfl

end Scan

end
end HP3D.Profile.Compact
