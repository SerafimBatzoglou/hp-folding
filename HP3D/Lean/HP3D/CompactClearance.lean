module

public import HP3D.CompactNeighbors

/-! The original count column is identically one. Apply the two sets of neighbor potentials. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

open Local.Batch.Quotient

theorem Flow.constant {p : ArcId → ℝ} (h : Flow p) : col p 0 = 1 := by
  have a : field 0 = 2^width-1 := by decide +kernel
  have b (j : ArcId) : bit 0 j = true := by
    change feature 0 (Trim.restore j).1 = true
    rw [feature,a,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact (Trim.restore j).1.isLt
  simp only [col,b,ite_true,mul_one,h.mass]

structure Clearance (z : ℕ → ℝ) (o : ℕ) : Prop where
  pairs : z 2 + z 4 - z 3 ≤ z (o+27)
  clear : 1 - (z 2 + z 4) - z 3 ≤ z (o+33)
  blank : 1 - (z 2 + z 4) ≤ z (o+41)
  follow : z (o+61) ≤ z (o+39)

open Neighbors in
theorem Flow.clearance {p : ArcId → ℝ} (h : Flow p) :
    Clearance (col p) 0 ∧ Clearance (col p) 286 := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := Neighbors.checked
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · have t := Dual.Bound.sound a h
    norm_num [pairsL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound b h
    norm_num [clearL,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound c h
    norm_num [blankL,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound d h
    norm_num [followL,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound e h
    norm_num [pairsR,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound f h
    norm_num [clearR,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound g h
    norm_num [blankR,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound i h
    norm_num [followR,Dual.amount] at t ⊢
    linarith only [t]

end
end HP3D.Profile.Compact
