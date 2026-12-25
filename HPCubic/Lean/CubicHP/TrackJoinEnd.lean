module

public import CubicHP.TrackJoined

/-! When the long join ends at width two the last ray must be free.
The short version has no such requirement. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def joinHead (s : Board) (t : ℕ) : Line :=
  if s.time 2 = s.time 1 + 2 then detour t (s.time 1)
  else crossing t (s.time 1) (s.time 2)

def joinWalk (s : Board) (t : ℕ) : Line :=
  if s.width = 2 then s.joinHead t else s.finish (s.joinHead t) true

structure Joined (s : Board) (free : Bool) (t : ℕ) : Prop where
  room : 2 ≤ s.width
  route : Detour t (s.time 1)
  first : s.H 0
  corner : s.H t
  last : s.H (s.time 1)
  cap : s.charge ≤ 2
  zero : (s.tail 2).charge = 0
  reset : s.ResetEnd free

namespace Joined
variable {s : Board} {t : ℕ} {free f : Bool} (v : s.Joined free t) (h : s.OK)
include v h

theorem head (x : f = true ∨ s.width = 2 ∧ f = free) :
    (s.upto 2).Draw f (s.joinHead t) := by
  have b := v.room
  have u : s.due 2 ≤ 2 := le_trans (h.mono b le_rfl) v.cap
  unfold joinHead
  split <;> rename_i p
  · have a := v.route
    constructor
    · change Weave.Run _ (s.time 2)
      rw [p]; exact a.run
    · change ∀ i < s.time 2, Slab 2 f _
      rw [p]; exact fun _ => a.zone f
    · intro i l
      change i ≤ 2 at l
      change detour _ _ (s.time i) = _
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · rw [h.first,a.origin]
      · exact a.middle
      rw [p,a.last]
    change Wins _ (s.time 2) s.H (s.due 2)
    rw [p]
    exact a.wins v.first v.corner v.last u
  have l := h.strict (show 1 < 2 by decide) b
  have := h.even 1 (by omega)
  have e := h.even 2 b
  have a : Crossing t (s.time 1) (s.time 2) := ⟨v.route,by omega,e⟩
  have z : f = true := by
    rcases x with x|⟨y,rfl⟩
    · exact x
    rcases v.reset with r|r
    · exact r
    rw [duration,y] at r
    exact False.elim (p r)
  subst f
  refine ⟨a.run,fun _ => a.zone,?_,a.wins v.first v.corner v.last u⟩
  intro i m
  change i ≤ 2 at m
  change crossing _ _ _ (s.time i) = _
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [h.first,a.origin]
  · exact a.middle
  exact a.last

theorem paid : s.Draw free (s.joinWalk t) := by
  unfold joinWalk
  split <;> rename_i p
  · have g : s.upto 2 = s := by rw [← p]; rfl
    have k := v.head h (.inr ⟨p,rfl⟩)
    rwa [g] at k
  have e : s.Exit free true := ⟨lt_of_le_of_ne v.room (Ne.symm p),v.zero,v.reset⟩
  exact e.finish h (v.head h (.inl rfl))

end Joined
end CubicHP.Ratio.Slide.Board
