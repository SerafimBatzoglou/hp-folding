module

public import CubicHP.TrackFamilies

/-! A right detour. The corner at time t touches both real centers.
The following two-step gap clears the ray at the second center. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def detour (t d i : ℕ) : Site :=
  let m := t+1+(d-t-3)/2
  if i < (t+1)/2 then (0,0,-(i:ℤ))
  else if i ≤ t then (0,1,(i:ℤ)-t)
  else if i ≤ m then (0,2,(t:ℤ)+1-i)
  else if i = m+1 then (1,2,(t:ℤ)+2-i)
  else if i ≤ d then (1,1,(i:ℤ)-d)
  else if i = d+1 then (1,2,0)
  else (2,2,0)

structure Detour (t d : ℕ) : Prop where
  first : 3 ≤ t
  rest : t+5 ≤ d
  odd : t % 2 = 1
  even : d % 2 = 0

namespace Detour
variable {t d i : ℕ} (h : Detour t d)
include h

set_option maxHeartbeats 900000 in
theorem run : Weave.Run (detour t d) (d+2) := by
  obtain ⟨a,b,c,e⟩ := h
  constructor
  · intro i l j r
    simp only [detour]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i l
  simp only [detour]
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals first | rfl | omega

theorem zone (free : Bool) (l : i < d+2) : Slab 2 free (detour t d i) := by
  obtain ⟨a,b,c,e⟩ := h
  simp only [detour]
  split_ifs <;> first | omega | constructor <;> simp [X,Y,Z]
  all_goals omega

theorem origin : detour t d 0 = diag 0 := by
  have := h.first
  rw [detour,ite_eq_left (by omega)]
  rfl

theorem middle : detour t d d = diag 1 := by
  have := h.rest
  simp only [detour]
  split_ifs <;> first | omega | simp [diag]

theorem corner : detour t d t = (0,1,0) := by
  have := h.first
  simp [detour,show ¬t < (t+1)/2 by omega]

theorem last : detour t d (d+2) = diag 2 := by
  have := h.rest
  simp only [detour]
  split_ifs <;> first | omega | rfl

theorem wins {H : ℕ → Prop} {k : ℕ} (l : H 0) (p : H t) (r : H d) (u : k ≤ 2) :
    Wins (detour t d) (d+2) H k := by
  have a := h.first
  have b := h.rest
  refine ⟨{(0,t),(t,d)},?_,?_⟩
  · have e : ((0,t) : Weave.Edge) ≠ (t,d) := by simp; omega
    rwa [Finset.card_insert_of_notMem (by simpa using e),Finset.card_singleton]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨show t ≤ d+2 by omega,show 0+1 < t by omega,l,p,?_⟩
    change Adj (detour t d 0) (detour t d t)
    rw [h.origin,h.corner]
    decide
  refine ⟨Nat.le_add_right _ _,show t+1 < d by omega,p,r,?_⟩
  change Adj (detour t d t) (detour t d d)
  rw [h.corner,h.middle]
  decide

end Detour
end CubicHP.Ratio.Slide.Board
