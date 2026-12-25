module

public import CubicHP.TrackReverse

/-! A reflected ladder sequence puts the first corner one step
from the start. Certify the resulting contact and time bound. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave CubicHP.Machine.Stack

namespace Slide.Board
variable {s : Board} {free : Bool}

theorem OK.reverse_first (h : s.OK) (b : 1 ≤ s.width) (l : 2 < s.time 1) :
    s.reversePlain 1 = (0,1,0) := by
  have k : s.time 1 ≤ s.duration := h.le b le_rfl
  have m : s.back.time (s.width-1) = s.duration - s.time 1 := by
    change s.duration - s.time (s.width-(s.width-1)) = _
    rw [Nat.sub_sub_self b]
  have e : s.back.time (s.width-1+1) = s.duration := by
    rw [Nat.sub_add_cancel b]
    exact h.back_length
  have p := h.back.plain_step (show s.width-1 < s.back.width by change _ < s.width; omega)
    (show s.back.time (s.width-1) < s.duration-1 by omega) (by omega)
  rw [m,e,show s.duration-(s.duration-s.time 1) = s.time 1 by omega,
      show s.duration-1-(s.duration-s.time 1) = s.time 1-1 by omega] at p
  have t : ladder (s.time 1) (s.time 1-1) = (0,1,0) := by
    rw [ladder,ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Prod.mk.injEq,true_and]
    omega
  rw [reversePlain,reflected,p,t]
  simp [mirror,move,X,Y,Z,Int.natCast_sub b]

theorem OK.incoming (h : s.OK) (b : 1 ≤ s.width) (v : s.ResetEnd free)
    (l : 2 < s.time 1) (u : s.charge ≤ 1) (p : s.H 1) (q : s.H (s.time 1)) :
    s.Draw free s.reversePlain := by
  refine ⟨h.reverse_run,fun _ => h.reverse_slab b v,fun _ => h.reverse_pins,?_⟩
  refine ⟨{(1,s.time 1)},by simpa using u,?_⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  refine ⟨h.le b le_rfl,l,p,q,?_⟩
  change Adj (s.reversePlain 1) (s.reversePlain (s.time 1))
  rw [h.reverse_first b l,h.reverse_pins b]
  decide

end Slide.Board

namespace Cost.BoardTime
variable {U : Type} {x : U → Bits} {s : U → Board} {i : U → ℕ}
    (h : BoardTime x s)
include h

theorem duration : Num x (fun u => (s u).duration) := Access.atNum h.time h.width

theorem back : BoardTime x (fun u => (s u).back) := by
  refine ⟨h.width,?_,?_⟩
  · intro V g y k src m
    exact (h.duration.via g src).sub (h.time g src ((h.width.via g src).sub m))
  intro V g y k src m
  exact Num.lit _ 0

theorem reversePlain (m : Num x i) :
    Location x (fun u => (s u).reversePlain (i u)) :=
  Location.trackMirror h.width.succ (h.back.plain (h.duration.sub m))

end Cost.BoardTime
end CubicHP.Ratio
