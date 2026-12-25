module

public import CubicHP.Scan

/-! The scan is canonical. Its distinct outputs exhaust all odd
    levels, so every possible witness for a row gives these indices. -/
@[expose] public section
namespace CubicHP
open Spell
variable {gs : List Gate} {ds : List ℕ} {B : ℕ}

theorem Row.odd (z : Row B gs ds) : z.back ∈ levels ds 1 := by
  apply mem_levels.mpr
  refine ⟨z.order.2.1.le.trans z.order.2.2,z.back_visit.parity.mpr ?_⟩
  have := z.le
  unfold Row.back
  omega

theorem Layout.returns (h : Layout B gs ds) :
    (Finset.range (gs.length+1)).image (returnVisit gs) = levels ds 1 := by
  have ints : Intervals B ds := by
    induction h with
    | last p sz => exact .last p sz
    | more p sz _ ih => exact .more p sz ih
  have inj : Set.InjOn (returnVisit gs) ↑(Finset.range (gs.length+1)) := by
    intro i hi j hj eq
    obtain ⟨x,lx,_,ex⟩ := h.indices (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    obtain ⟨y,ly,_,ey⟩ := h.indices (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact lx.symm.trans ((x.same_level y (ex.trans (eq.trans ey.symm))).trans ly)
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,_,_,ey⟩ := h.indices (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact ey ▸ y.odd
  · rw [Finset.card_image_of_injOn inj,Finset.card_range]
    have := supply_ratio ints
    have := h.length
    omega

theorem Row.canonical (z : Row B gs ds) (h : Layout B gs ds) :
    z.first = firstVisit gs z.level ∧ z.back = returnVisit gs z.level := by
  have mem := z.odd
  rw [← h.returns] at mem
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp mem
  obtain ⟨y,ly,fy,by'⟩ := h.indices (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨u,v,_⟩ := z.same_passes y (by'.trans e).symm
  rw [u,ly]
  exact ⟨v.trans fy,e.symm⟩

end CubicHP
