module
public import TriAPX.Variation

/-! Count the two corner cuts of a tight bounding hexagon by
reflecting a half-open rectangle. -/
@[expose] public section
namespace TriAPX
open Finset

def wedge (t : ℤ) : Finset Site :=
  (Ico 0 t ×ˢ Icc 0 t).filter fun z => z.1+z.2 < t

theorem in_wedge {z : Site} {t : ℤ} :
    z ∈ wedge t ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 < t := by
  simp only [wedge,mem_filter,mem_product,mem_Ico,mem_Icc]
  omega

theorem wedge_size {t : ℤ} (ht : 0 ≤ t) :
    2 * ((wedge t).card : ℤ) = t*(t+1) := by
  let D := Ico 0 t ×ˢ Icc 0 t
  let W := D.filter fun z => ¬ z.1+z.2 < t
  let reflect := fun z : Site => (t-1-z.1,t-z.2)
  have rev (z : Site) : reflect (reflect z) = z := by
    simp only [reflect,Prod.ext_iff]
    omega
  have eq : (wedge t).card = W.card := by
    refine card_bij (fun z _ => reflect z) ?_ ?_ ?_
    · intro z hz
      rw [in_wedge] at hz
      simp only [W,D,reflect,mem_filter,mem_product,mem_Ico,mem_Icc]
      omega
    · intro a _ b _ h
      simpa only [rev] using congrArg reflect h
    intro z hz
    refine ⟨reflect z,?_,rev z⟩
    simp only [W,D,mem_filter,mem_product,mem_Ico,mem_Icc] at hz
    simp only [in_wedge,reflect]
    omega
  have h : (wedge t).card + W.card = D.card := card_filter_add_card_filter_not _
  rw [←eq] at h
  have count := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [D,Int.natCast_add,card_product,Int.natCast_mul,Int.card_Ico,Int.card_Icc,
    sub_zero,Int.toNat_of_nonneg ht,Int.toNat_of_nonneg (show 0 ≤ t+1 by omega)] at count
  omega

end TriAPX
