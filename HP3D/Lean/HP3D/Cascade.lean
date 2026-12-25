module

public import HP3D.AtTip

/-! Route each long of a shifted run using one extra base site.
Only the final variant takes two new bases. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

variable {y : ℤ} {m : ℕ}

theorem side_ne (_hy : y = 0 ∨ y = 1) : side y ≠ 0 := by unfold side; omega

theorem abscissa {x u z : ℤ} (e : x ≠ u) : pt x y z ≠ pt u y z :=
  fun h => e (congrFun h 0)

theorem same_entry (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Step (pt x y z) (tip x y z) := by
  rcases hy with rfl|rfl <;> simp [tip,step_delta] <;> decide

theorem prev_entry (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Step (pt (x+side y) y z) (tip x y z) := by
  rcases hy with rfl|rfl <;> simp [tip,step_delta,side] <;> decide

theorem tip_slot (x z : ℤ) (hy : y = 0 ∨ y = 1) : tip x y z ∈ slot x y z := by
  simpa only [ray_zero] using in_slot x y z hy 0

theorem oriented_ports (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Ports (tip x y z) (tip (x-side y) y z) (out y) := by
  rcases hy with rfl|rfl
  · rw [show x-side 0 = x+1 by unfold side; omega]
    exact slot_pair x _ _ (.inl rfl)
  have k := (slot_pair (x-side 1) _ z (.inr rfl)).flip
  rw [show x-side 1+1 = x by unfold side; omega] at k
  exact k

def slideSlots (x y z : ℤ) :=
  insert (tip (x+side y) y (z-side y)) (slot x y z ∪ highSlot x y (z-side y))

def finalSlots (x y z : ℤ) :=
  insert (tip (x+side y) y (z-side y))
    (slot x y (z-side y) ∪ highSlot (x-side y) y (z-side y))

theorem slide_out (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    outside (slideSlots x y z) ∧ outside (finalSlots x y z) := by
  constructor <;> rintro p (rfl|h|h)
  all_goals first
    | exact slot_outside _ _ _ _ (tip_slot _ _ hy)
    | exact slot_outside _ _ _ _ h
    | exact slot_outside _ _ _ _ (highSlot_sub _ _ hy h)

theorem shifted (x z : ℤ) (hy : y = 0 ∨ y = 1) (l : 2 ≤ m) :
    AtBoth m 7 (pt (x+side y) y z) (pt x y z) (slideSlots x y z) := by
  have k := side_ne hy
  have e := (shift_ports x z hy).flip
  have h := (slide_out x z hy).1
  refine base_and_top e (shifted_entry _ z hy) (same_entry _ z hy)
    (abscissa (by omega)) ?_ ?_ ?_ ?_ ?_ (in_high e).2 (.inl rfl)
    (.inr (.inl (tip_slot _ _ hy))) ?_ (h.avoid hy _ _) (h.avoid hy _ _) l
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side] <;> decide
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side,out] <;> decide
  · apply Step.symm
    rcases hy with rfl|rfl <;> simp [step_delta,tip,side,out] <;> decide
  · apply Step.symm
    rcases hy with rfl|rfl <;> simp [step_delta,tip,out] <;> decide
  · rw [rays_up]
    rintro (h|h) <;>
      have := (slot_unique (tip_slot _ _ hy) (highSlot_sub _ _ hy h)).1 <;> omega
  rintro p (u|u)
  · exact .inr (.inr u)
  exact .inr (.inl (highSlot_sub _ _ hy u))

theorem cascade_end (x z : ℤ) (hy : y = 0 ∨ y = 1) (l : 2 ≤ m) :
    AtBoth m 7 (pt (x+side y) y z) (pt x y z) (finalSlots x y z) := by
  have k := side_ne hy
  have e := oriented_ports x (z-side y) hy
  have h := (slide_out x z hy).2
  refine base_and_top e (shifted_entry _ z hy) (shifted_entry _ z hy)
    (abscissa (by omega)) ?_ ?_ ?_ ?_ ?_ (in_high e).1 (.inl rfl)
    (.inr (.inl (tip_slot _ _ hy))) ?_ (h.avoid hy _ _) (h.avoid hy _ _) l
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side] <;> decide
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side,out] <;> decide
  · apply Step.symm
    rcases hy with rfl|rfl <;> simp [step_delta,tip,out] <;> decide
  · apply Step.symm
    rcases hy with rfl|rfl <;> simp [step_delta,tip,side,out] <;> decide
  · rw [rays_up]
    rintro (h|h) <;>
      have := (slot_unique (tip_slot _ _ hy) (highSlot_sub _ _ hy h)).1 <;> omega
  rintro p (u|u)
  · exact .inr (.inl (highSlot_sub _ _ hy u))
  exact .inr (.inr u)

end HP3D.Lower
