module

public import HP3D.SixPrism

/-! Bound the full ordered geometric volume by discarding a one-column rim in each footprint direction. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

def coreRange (w : ℕ) := Ico (1:ℤ) ((w:ℤ)-1)

theorem core_size (w : ℕ) : (coreRange w).card = w-2 := by
  rw [coreRange,Int.card_Ico]; omega

theorem bulk (w n : ℕ) :
    66*(w*n) ≤ volume (slab w n) + 132*(w+n) := by
  let d := fun x => (FccHP.star x ∩ slab w n).card
  have h (x : ℤ) (e : x ∈ coreRange w) (z : ℤ) (g : z ∈ coreRange n) :
      66 ≤ ∑ y ∈ heights, d (pos (x,z,y)) := by
    rw [← total_fan]
    obtain ⟨l,r⟩ := mem_Ico.mp e
    obtain ⟨a,b⟩ := mem_Ico.mp g
    exact sum_le_sum fun y _ => Prism.interior (w:=w) (n:=n) (p:=pt x y z) l
      (by rw [px]; omega) a (by rw [pz]; omega)
  have k : (w-2)*((n-2)*66) ≤ volume (slab w n) := by
    calc
      _ = ∑ _x ∈ coreRange w, ∑ _z ∈ coreRange n, 66 := by simp [core_size]
      _ ≤ ∑ x ∈ coreRange w, ∑ z ∈ coreRange n, ∑ y ∈ heights, d (pos (x,z,y)) :=
        sum_le_sum fun x e => sum_le_sum fun z g => h x e z g
      _ ≤ _ := by
        unfold Lower.volume
        change _ ≤ ∑ y ∈ slab w n, d y
        rw [slab,sum_image inj.injOn,sum_product]
        have sub (m : ℕ) : coreRange m ⊆ Ico (0:ℤ) m := by
          intro j a
          have := mem_Ico.mp a
          exact mem_Ico.mpr (by omega)
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub w) (by intros; omega))
        apply sum_le_sum
        intro x _
        rw [sum_product]
        exact sum_le_sum_of_subset_of_nonneg (sub n) (by intros; omega)
  have d₁ := Nat.mul_le_mul_right n (show w ≤ w-2+2 by omega)
  have d₂ := Nat.mul_le_mul_left (w-2) (show n ≤ n-2+2 by omega)
  have d₃ : w-2 ≤ w := by omega
  nlinarith only [k,d₁,d₂,d₃]

end Prism
end

end Tiles

end HP3D.Profile.Runs
