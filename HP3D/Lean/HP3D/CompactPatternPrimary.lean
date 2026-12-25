module

public import HP3D.CompactPatternSimplex
public import HP3D.CompactScanForms

/-! The twelve affine factors and the stronger lower bound for the positive gap rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
open Local.Batch.Quotient (observe)

def primary (l b x g M v : ℝ) : ℕ → ℝ
  | 0 => 1-g
  | 1 => g-l
  | 2 => b-g
  | 3 => refPrice (x+v) g M-(744-138*g-145*M)/200
  | 4 => refPrice (x+v) g M-(720-75*g-112*M)/200
  | 5 => refPrice (x+v) g M-(149+50*g-60*x)/50
  | 6 => refPrice (x+v) g M-(35+12*g-9*x)/12
  | 7 => refPrice (x+v) g M-543/128*(1-g)-347/256*M
  | 8 => refPrice (x+v) g M-8877/2000+827/200*g+427/200*M
  | 9 => refPrice (x+v) g M-(205+9*g-157*M)/60
  | 10 => refPrice (x+v) g M-(49+6*g-37*M)/15
  | 11 => refPrice (x+v) g M-(311+41*g-216*M)/96
  | _ => 0

theorem primary_nonneg {z : ℕ → ℝ} {l b : ℝ} (t : Middle.Input z l b)
    (i : ℕ) : 0 ≤ primary l b (z 1) (z 2) (z 3) (z 4) i := by
  have p := t.pos 4
  unfold primary
  split
  · linarith only [show z 2+z 4 ≤ 1 from t.stats.used,p]
  · exact sub_nonneg.mpr t.lower
  · exact sub_nonneg.mpr t.upper
  · have a := t.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 2 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 34 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 33 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,t.firstRun,t.otherRun]
  · have a := t.miss 8 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 35 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p]
  · have a := t.miss 36 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,t.pos 7,t.remainder]
  · have a := t.miss 37 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a
    unfold refPrice
    linarith only [a,p,t.pos 7,t.remainder]
  · exact le_rfl


theorem affine_rate {z : ℕ → ℝ} {l b : ℝ} (t : Middle.Input z l b) :
    164962/1000000 + 1499/10000*z 4 ≤ z 2 := by
  have a := t.miss 4 (by decide +kernel)
  have c := t.miss 8 (by decide +kernel)
  have d := t.miss 32 (by decide +kernel)
  norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.D,observe] at a c d
  linarith only [a,c,d,t.pos 4,t.firstRun,t.otherRun]

end Pattern
end
end HP3D.Profile.Compact
