module

public import FccHP.Traversal

/-! Two adjacent strip counts certify all but quadratically many H
endpoints on the intervening segment of middle sites. -/
@[expose] public section
namespace FccHP.Fold
open Panel Rising
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {y z t L U : ℤ}

def tipCost (M : ℕ) := 2*(M*(M+4)+4+2*M)+2

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

theorem tip_count (c : Corridor N M l u y z L U) (e : Corridor N M l u z t L U)
    (many : 5 ≤ (Finset.Icc L U).card) :
    ∃ E : Finset Site, E.card ≤ tipCost M ∧
      ∀ i : Idx w, f.pos i ∈ incident f x d v p l z L U → f.pos i ∉ E →
        a.Lower y z i ∨ a.Upper z t i := by
  obtain ⟨A⟩ := a.bottom_census c
  obtain ⟨B⟩ := a.top_census e
  have cols := c.cols
  have rows := e.rows
  have rows' := c.rows
  have ord := c.ord
  have l1 := c.markers.lt
  have l2 := e.markers.lt
  have low := A.missing_bound ord (by unfold Margin; omega) (by omega)
  have high := B.missing_bound ord (by unfold Margin; omega) (by omega)
  have l0 := Nat.mul_le_mul_right (M+4) (A.width many)
  have h := Nat.mul_le_mul_right (M+4) (B.width many)
  let R := incident f x d v p l z L U \ a.toRising.mandatory z L U
  have r : R.card = 2 := a.toRising.segment (by omega) e.markers.left (by omega) ord
  refine ⟨R ∪ (A.missing ∪ B.missing),?_,?_⟩
  · have := Finset.card_union_le R (A.missing ∪ B.missing)
    have := Finset.card_union_le A.missing B.missing
    unfold tipCost
    omega
  · intro i m good
    have regular : f.pos i ∈ a.toRising.mandatory z L U := by
      by_contra bad
      exact good (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨m,bad⟩))
    rcases Finset.mem_union.mp regular with g|g
    · obtain ⟨j,hj,v⟩ := Finset.mem_image.mp g
      rw [Finset.mem_Ico] at hj
      right
      apply a.upper_of_arrival e B
      by_contra bad
      exact good (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr (by omega),v⟩,bad⟩)))
    · obtain ⟨j,hj,v⟩ := Finset.mem_image.mp g
      rw [Finset.mem_Ioc] at hj
      left
      apply a.lower_of_arrival c A
      by_contra bad
      exact good (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr (by omega),v⟩,bad⟩)))

end Bounded
end FccHP.Fold
