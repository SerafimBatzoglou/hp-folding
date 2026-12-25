module

public import FccHP.StackBound
public import FccHP.TurnWalk
public import FccHP.VisitStats

/-! Index the sites of a forward visit from left to right.
The middle row has just one letter. -/
@[expose] public section
namespace FccHP.Stack
open Route Letter
variable {m n q k M : ℕ} {L : Alphabet q k M} {b : Tag q} {V : Visit} {s t x : ℤ}

namespace Visit

def mid (V : Visit) := 2*(V.a - V.l)
def last (V : Visit) := 2*(V.r - V.l)

def point (V : Visit) (t : ℤ) : Site :=
  if t < V.mid then (V.l+t/2,V.y-1+t%2,V.z)
  else if t = V.mid then (V.a,V.y,V.z)
  else (V.a+1+(t-V.mid-1)/2,V.y+(t-V.mid-1)%2,V.z)

theorem injective (V : Visit) : Function.Injective V.point := by
  intro i j h
  simp only [point] at h
  repeat' split at h
  all_goals simp only [Prod.mk.injEq] at h; simp [mid] at *; omega

theorem move (V : Visit) (t : ℤ) : Near (V.point t) (V.point (t+1)) := by
  have lemma1 (w : Site) : Near w (w.1+1,w.2.1,w.2.2) := xstep _ _ _
  have lemma2 (w : Site) : Near w (w.1,w.2.1+1,w.2.2) := ystep _ _ _
  have lemma3 (w : Site) : Near w (w.1+1,w.2.1-1,w.2.2) := by
    have h := corner (w.1+1) (w.2.1-1) w.2.2
    rw [add_sub_cancel_right,sub_add_cancel] at h
    exact adj_symm h
  let u := V.point t
  have cases : V.point (t+1) = (u.1+1,u.2.1,u.2.2) ∨
      V.point (t+1) = (u.1,u.2.1+1,u.2.2) ∨ V.point (t+1) = (u.1+1,u.2.1-1,u.2.2) := by
    dsimp [u,point]
    repeat' split
    all_goals simp only [Prod.mk.injEq]; simp [mid] at *; omega
  rcases cases with e|e|e
  · rw [e]; exact lemma1 u
  · rw [e]; exact lemma2 u
  · rw [e]; exact lemma3 u

end Visit
end FccHP.Stack
