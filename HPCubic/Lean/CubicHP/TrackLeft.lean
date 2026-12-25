module

public import CubicHP.TrackRearPad

/-! A short entrance followed by the reflection of the right detour.
The charged corner is measured backwards from the second marker. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def leftTurn (t d : ℕ) := reflected 3 d (detour t (d-2))

structure LeftTurn (s : Board) (t : ℕ) : Prop where
  short : s.time 1 = 2
  route : Detour t (s.time 2-2)
  first : s.H (s.time 1)
  corner : s.H (s.time 2-t)
  last : s.H (s.time 2)
  cap : s.charge ≤ 2

variable {s : Board} {t d : ℕ} {free rev : Bool}

theorem Detour.left_zone (u : Detour t d) {i : ℕ} (l : i < d+2) :
    Slab 2 true (reflected 3 (d+2) (detour t d) i) := by
  by_cases a : i = 0
  · rw [a,reflected,Nat.sub_zero,u.last]
    constructor <;> decide
  obtain ⟨e,f,g,h⟩ := u.zone false (show d+2-i < d+2 by omega)
  have := h.resolve_right (fun v => Bool.false_ne_true v.1)
  constructor <;> simp [reflected,mirror,X,Y,Z] at * <;> omega

theorem LeftTurn.draw (p : s.LeftTurn t) (h : s.OK) (b : 2 ≤ s.width) :
    (s.upto 2).Draw true (leftTurn t (s.time 2)) := by
  let d := s.time 2-2
  have v : Detour t d := p.route
  have z : s.time 2 = d+2 := by have := v.first; have := v.rest; unfold d at *; omega
  change (s.upto 2).Draw true (reflected 3 (s.time 2) (detour t d))
  constructor
  · change Weave.Run _ (s.time 2)
    rw [z]
    exact reflected_run 3 v.run
  · change ∀ i < s.time 2, Slab 2 true _
    rw [z]
    exact fun _ a => v.left_zone a
  · intro i l
    change i ≤ 2 at l
    change reflected 3 (s.time 2) _ (s.time i) = _
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [h.first,reflected,Nat.sub_zero,z,v.last]; rfl
    · rw [p.short,reflected,z,Nat.add_sub_cancel,v.middle]; rfl
    rw [reflected,Nat.sub_self,v.origin]; rfl
  change Wins _ (s.time 2) s.H (s.due 2)
  rw [z]
  apply reflected_wins
  apply v.wins _ _ _ (le_trans (h.mono b le_rfl) p.cap)
  · exact (show s.H (d+2) from z ▸ p.last)
  · rw [← z]; exact p.corner
  rw [show d+2-d = 2 by omega,← p.short]
  exact p.first

theorem LeftTurn.paid (p : s.LeftTurn t) (h : s.OK) (e : s.Exit free rev) :
    s.Draw free (s.finish (leftTurn t (s.time 2)) rev) :=
  e.finish h (p.draw h e.room.le)

end CubicHP.Ratio.Slide.Board
