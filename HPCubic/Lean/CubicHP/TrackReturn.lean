module

public import CubicHP.TrackReturnParts

/-! Combine the separated halves and locate all witness sites. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board.Returning
open Weave

variable {u d n : ℕ} (v : Returning u d n)
include v

theorem arc : Arc (returning u d n) 0 n (0,0,0) (2,2,0)
    (fun p => FrontSpace p ∨ RearSpace p) := by
  apply (return_front_arc v.first v.even v.gap v.middle).chain
    (return_rear_arc v.middle v.long v.endEven) rfl (by decide)
  intro p a b
  rcases b with h|rfl|rfl|rfl|rfl
  · rcases a with y|y|rfl
    · omega
    · omega
    simp [diag,X] at h
  all_goals simp [FrontSpace,diag,X,Y,Z] at a

theorem zone (free : Bool) {i : ℕ} (l : i < n) : Slab 2 free (returning u d n i) := by
  have m : returning u d n i ≠ diag 2 := fun e =>
    l.ne (v.arc.run.simple _ l.le _ le_rfl (e.trans v.arc.stop.symm))
  have p := v.arc.mem i (Nat.zero_le _) l.le
  generalize returning u d n i = q at m p ⊢
  rcases p with (h|h|rfl)|(h|rfl|rfl|rfl|rfl)
  · exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  exact False.elim (m rfl)

theorem low : returning u d n u = (0,1,-1) := by
  have := v.gap
  rw [returning,Double.join_left _ _ (by omega),returnFront,via_left le_rfl]
  exact (ramp_arc v.first v.even).stop

theorem before : returning u d n (d-1) = (1,1,-1) := by
  have := v.gap
  rw [returning,Double.join_left _ _ (by omega),returnFront,via_right (by omega) le_rfl,
    Double.join_left _ _ le_rfl]

theorem mid : returning u d n d = diag 1 := by
  rw [returning,Double.join_left _ _ le_rfl]
  exact (return_front_arc v.first v.even v.gap v.middle).stop

theorem after : returning u d n (d+1) = (0,1,0) := by
  rw [returning,Double.join_right _ _ (by omega)]
  exact (return_rear_arc v.middle v.long v.endEven).start

theorem late : returning u d n (n-1) = (1,2,0) := by
  have := v.long
  rw [returning,Double.join_right _ _ (by omega),returnRear,via_right (by omega) (by omega),
    lastThree,Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]

end CubicHP.Ratio.Slide.Board.Returning
