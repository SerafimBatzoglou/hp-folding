module

public import SquareHP.FrameTrack

/-! The actual sublists supply the radii, height, width, and coverage
    of every divider, terminal and slot. -/
@[expose] public section
namespace SquareHP.Strip.Track.Drawn
variable {B : Track} {Q e : ℤ} (H : B.Drawn Q e)
include H

theorem one_bar {j : ℕ} {r : ℤ} (h : j < 10) (eq : B.rad j = r) :
    B.BarInfo (B.bar j r) r := by
  have u := H.full.1
  unfold bar part
  refine ⟨H.chain.cover u (by decide) le_rfl h ?_,?_,(segment_b ..).ge,?_⟩
  · intro t a b
    rw [show t = j by omega,eq]
  · rw [segment_y,H.full.2.level]
  rw [H.chain.length u h h,extent_succ,eq]
  omega

theorem ends (s : Bool) : B.BarInfo (B.endBar s) (44*B.Z) := by
  unfold endBar
  split_ifs <;> exact H.one_bar (by decide) rfl

theorem dividers (s : Bool) : B.BarInfo (B.divider s) (38*B.Z) := by
  unfold divider
  split_ifs <;> exact H.one_bar (by decide) rfl

theorem nested {i j : ℕ} (a : 1 ≤ i) (b : i ≤ j) (c : j ≤ 8) (r : ℤ) :
    (B.part i j r).Within B.core 0 := by
  apply H.chain.nested H.full.1 a c (by omega) (by decide)
  intro t
  have := H.lower t
  have := H.pos
  omega

theorem divider_inside : (B.divider false).Within B.core 0 := by
  simp only [divider,bar,Bool.false_eq_true,↓reduceIte]
  split <;> exact H.nested (by decide) le_rfl (by decide) _

theorem two_square {i : ℕ} {t : ℤ} (a : 1 ≤ i) (c : i+1 ≤ 8)
    (l : B.rad i = 30*B.Z+t) (r : B.rad (i+1) = 30*B.Z+t) : B.SlotInfo (B.slot i t) t := by
  have u := H.full.1
  have h : i+1 < 10 := by omega
  unfold slot
  refine ⟨H.chain.cover u (by decide) (by omega) h ?_,?_,
    H.nested a (by omega) c _,(segment_b ..).ge,?_⟩
  · intro j b d
    rcases (by omega : j = i ∨ j = i+1) with g|g
    · exact g.symm ▸ l.ge
    · exact g.symm ▸ r.ge
  · unfold part
    rw [segment_y,H.full.2.level]
  unfold part
  rw [H.chain.length u (by omega) h,extent_succ,extent_succ,l,r]
  omega

theorem slots : B.SlotInfo B.first B.x ∧ B.SlotInfo B.second B.y ∧ B.SlotInfo B.third B.z :=
  ⟨H.two_square (i := 1) (by decide) (by decide) rfl rfl,
    H.two_square (i := 4) (by decide) (by decide) rfl rfl,
    H.two_square (i := 7) (by decide) (by decide) rfl rfl⟩

end SquareHP.Strip.Track.Drawn
