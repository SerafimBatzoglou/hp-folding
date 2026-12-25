module

public import SquareHP.TrimmedFrames

/-! Exact accounting for frame ends and arbitrary missing labels.
    Widths and the slack are in lattice units. -/
@[expose] public section
namespace SquareHP.Strip.Frames
variable {ι : Type} [DecidableEq ι] {I D F : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  {S : ι → Section} {width : ι → ℤ}
  (H : Frames F I D S width n r p Q Z e)
include H

theorem total_cost (ha : 0 ≤ a) (hz : 0 ≤ Z) :
    (∑ i ∈ F, width i) ≤ (∑ i ∈ F, ((kept D S a i).card : ℤ)) +
      2*a*F.card + 689*Z*D.card := by
  have one (i) (m : i ∈ F) : width i ≤ ((kept D S a i).card:ℤ) + 2*a +
      (if i ∈ D then 689*Z else 0) := by
    by_cases h : i ∈ D
    · have := H.bound i m
      rw [ite_eq_left h]
      omega
    have := H.length i m h
    simp only [kept,ite_eq_right h,Section.Trim,Int.card_Ico]
    omega
  have k := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at k
  have sub : F.filter (fun i => i ∈ D) ⊆ D := fun _ m => (Finset.mem_filter.mp m).2
  have lim := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Finset.card_le_card sub))
    (show 0 ≤ 689*Z by omega)
  rw [mul_comm (2*a),mul_comm (689*Z)]
  exact k.trans (by omega)

theorem budget (G : Packing I D n r p v Q Z e) (pos : 0 ≤ e) (small : 7*e < 2*Z)
    (large : 120*e < a) (trim : 2*e+2*a*F.card ≤ Z) (length : 0 ≤ Q) :
    ((blank F D S Q e a).card:ℤ) ≤ 4001*Z+689*Z*D.card := by
  have h := H.incl (a := a) (by omega)
  have k := Finset.card_le_card h
  have t := H.total_cost (a := a) (by omega) (by omega)
  rw [← H.filled_count G pos small large] at t
  have m := H.total
  unfold blank
  rw [Finset.card_sdiff_of_subset h,Int.card_Ico]
  rw [Int.card_Ico] at k
  omega

end SquareHP.Strip.Frames
