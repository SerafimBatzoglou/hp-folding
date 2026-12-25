module

public import HP3D.Tokens

/-! One-gap patches. The shifted route also handles an ordinary
bypass while keeping the predecessor's elevated ray free. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier

inductive Solo
  | empty | one | vacant | replace
  | back | front | away | lift | shift | last
  deriving DecidableEq

namespace Solo

def accepts : Solo → ℕ → Prop
  | empty,m => m = 0
  | one,m | vacant,m | replace,m => m = 1
  | _,m => 2 ≤ m

def uses : Solo → List Token
  | empty => []
  | one => [(0,base)]
  | vacant => [((-1,1),center)]
  | replace => [((0,-1),center)]
  | back => full (-1,0) ++ full 0
  | front => full 0 ++ full (1,0)
  | away => full 0 ++ full (0,1)
  | lift => full (-1,1) ++ full (0,1)
  | shift => [((-1,1),base)] ++ (full 0 ++ [((0,1),top)])
  | last => [((-1,1),base)] ++ (full (0,1) ++ [((1,1),top)])

variable {y : ℤ} {m : ℕ}

theorem left_port (h : valid y) (x z : ℤ) (l : 2 ≤ m) :
    AtBoth m 5 (pt (x+side y) y z) (pt x y z)
      (slot (x+side y) y z ∪ slot x y z) := by
  have r := oriented_ports (x+side y) z h
  rw [add_sub_cancel_right] at r
  exact by_ports h l r (same_entry _ _ h) (same_entry _ _ h)
    (by have := side_ne h; omega)

theorem right_port (h : valid y) (x z : ℤ) (l : 2 ≤ m) :
    AtBoth m 5 (pt (x+side y) y z) (pt x y z)
      (slot x y z ∪ slot (x-side y) y z) := by
  have r := prev_entry (x-side y) z h
  rw [sub_add_cancel] at r
  exact by_ports h l (oriented_ports x z h) (prev_entry _ _ h) r
    (by have := side_ne h; omega)

theorem across_clear (h : valid y) (p : Pos) (l : 2 ≤ m) :
    AtBoth m 7 (point y (p+(-1,0))) (point y p) (rent y p shift.uses) := by
  simp only [uses,rent_append,rent_one,rent_full h,land,point,column,knob,
    add_zero,Prod.fst_add,Prod.snd_add,axis_minus h,axis_plus h]
  refine (shifted _ _ h l).mono ?_ le_rfl
  rintro a (rfl|v|v)
  · exact .inl rfl
  · exact .inr (.inl v)
  refine .inr (.inr (top_covers h _ ?_))
  simpa only [Prod.fst_add,Prod.snd_add,add_zero,axis_plus h] using v

theorem last_clear (h : valid y) (p : Pos) (l : 2 ≤ m) :
    AtBoth m 7 (point y (p+(-1,0))) (point y p) (rent y p last.uses) := by
  simp only [uses,rent_append,rent_one,rent_full h,land,point,column,knob,
    Prod.fst_add,Prod.snd_add,add_zero,axis_minus h,axis_plus h]
  refine (cascade_end _ _ h l).mono ?_ le_rfl
  rintro a (rfl|v|v)
  · exact .inl rfl
  · exact .inr (.inl v)
  refine .inr (.inr (top_covers h _ ?_))
  simpa only [Prod.fst_add,Prod.snd_add,axis_plus h] using v

theorem direct (h : valid y) (x z : ℤ) :
    Step (pt (x+side y) y z) (pt x y z) := by
  rcases h with rfl|rfl <;> simp [step_delta,side] <;> decide

theorem physical (h : valid y) (p : Pos) {j : Solo} (l : j.accepts m) :
    Placed [m] (edgeZone (point y (p+(-1,0))) (point y p) (rent y p j.uses))
      (point y (p+(-1,0))) (point y p) 7 {site (point y (p+(-1,0))),site (point y p)} := by
  cases j
  case shift => exact (across_clear h p l).1
  case last => exact (last_clear h p l).1
  all_goals simp only [uses,rent_append,rent_one,rent_full h,land,point,column,knob,
    add_zero,Prod.fst_add,Prod.snd_add,axis_minus h,axis_plus h,accepts] at *
  · subst m
    refine (hh (direct h _ _)).mono ?_ (by decide) (Subset.refl _)
    exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · subst m
    exact ((AtBoth.via (prev_entry _ _ h) (same_entry _ _ h)
      (abscissa (by have := side_ne h; omega))).mono (Set.Subset.refl _) (by decide)).1
  · subst m
    have a := vacant_single (axis y p.1 + side y) (axis y p.2) h
    rw [add_sub_cancel_right] at a
    exact (a.mono (Set.Subset.refl _) (by decide)).1
  · subst m
    have a := exchange_single (axis y p.1) (axis y p.2 + side y) h
    rw [add_sub_cancel_right] at a
    exact (a.mono (Set.Subset.refl _) (by decide)).1
  · exact ((left_port h _ _ l).mono (Set.Subset.refl _) (by decide)).1
  · exact ((right_port h _ _ l).mono (Set.Subset.refl _) (by decide)).1
  · exact ((transfer _ _ h l).mono (Set.Subset.refl _) (by decide)).1
  exact ((lift_pair _ _ h l).mono (Set.Subset.refl _) (by decide)).1

end Solo
end
end HP3D.Lower.Patch
