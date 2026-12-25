module

public import HP3D.StripFlexPrice

/-! Crossing moves may replace the last layer by a translated superset, even with the 48-contact counter cap. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

theorem shifted_count {a b : ℕ} (z n : ℕ) (e : ∀ i, a.testBit i → b.testBit (z+i)) :
    countBits n a ≤ countBits n b := by
  have p : (support a).image (z+·) ⊆ support b := by
    intro i g
    obtain ⟨j,l,rfl⟩ := mem_image.mp g
    exact in_support.mpr (e _ (in_support.mp l))
  have h := card_le_card p
  rw [card_image_of_injective _ (fun _ _ q => Nat.add_left_cancel q)] at h
  rcases (pop_limit n b).2 with u|u
  · exact (pop_limit n a).1.trans u
  exact (count_bound n a).trans (h.trans u)

theorem shift_contacts {a b c d : ℕ} (z : ℕ)
    (h : included ((a &&& innerGrid) <<< z) (b &&& innerGrid))
    (k : included (c <<< z) d) : forward a c ≤ forward b d := by
  unfold forward
  generalize offsets = ds
  induction ds with
  | nil => simp
  | cons t ds ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add (shifted_count z _ ?_) ih
    intro i g
    unfold overlap at *
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at g ⊢
    constructor
    · apply included_bits h
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
        show z+i-z=i by omega]
      exact g.1
    apply included_bits k
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show t+(z+i)-z=t+i by omega]
    exact g.2

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
