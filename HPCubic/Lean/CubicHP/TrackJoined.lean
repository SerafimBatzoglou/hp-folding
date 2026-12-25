module

public import CubicHP.TrackDelayTime

/-! The long join from exchange.py. Pass the second gap below the
two ground points used to approach the first center. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def crossing (t d e i : ℕ) : Site :=
  if i < (t+1)/2 then (0,0,-(i:ℤ))
  else if i ≤ t then (0,1,(i:ℤ)-t)
  else if i ≤ t+1+(d-t-5)/2 then (0,2,(t:ℤ)+1-i)
  else if i ≤ d-3 then (0,3,(i:ℤ)+3-d)
  else if i = d-2 then (1,3,0)
  else if i = d-1 then (1,2,0)
  else if i ≤ d+1 then (1,1,(d:ℤ)-i)
  else if i ≤ d+1+(e-d-2)/2 then (1,2,(d:ℤ)+1-i)
  else (2,2,(i:ℤ)-e)

structure Crossing (t d e : ℕ) : Prop where
  turn : Detour t d
  long : d+4 ≤ e
  even : e%2 = 0

namespace Crossing
variable {t d e i : ℕ} (v : Crossing t d e)
include v

set_option maxHeartbeats 2200000 in
theorem run : Weave.Run (crossing t d e) e := by
  obtain ⟨⟨a,b,c,h⟩,f,g⟩ := v
  constructor
  · intro i l j r
    simp only [crossing]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i l
  simp only [crossing]
  split_ifs <;> first | omega | simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

theorem zone (l : i < e) : Slab 2 true (crossing t d e i) := by
  obtain ⟨⟨a,b,c,h⟩,f,g⟩ := v
  simp only [crossing]
  split_ifs <;> first | omega | constructor <;> simp [X,Y,Z]
  all_goals omega

theorem origin : crossing t d e 0 = diag 0 := by
  have := v.turn.first
  rw [crossing,ite_eq_left (by omega)]
  rfl

theorem middle : crossing t d e d = diag 1 := by
  have := v.turn.rest
  simp only [crossing]
  split_ifs <;> first | omega | simp [diag]

theorem corner : crossing t d e t = (0,1,0) := by
  have := v.turn.first
  simp [crossing,show ¬t < (t+1)/2 by omega]

theorem last : crossing t d e e = diag 2 := by
  have := v.turn.rest
  have := v.long
  simp only [crossing]
  split_ifs <;> first | omega | simp [diag]

theorem wins {H : ℕ → Prop} {k : ℕ}
    (l : H 0) (p : H t) (r : H d) (u : k ≤ 2) : Wins (crossing t d e) e H k := by
  have a := v.turn.first
  have b := v.turn.rest
  have g := v.long
  refine ⟨{(0,t),(t,d)},?_,?_⟩
  · have e : ((0,t) : Weave.Edge) ≠ (t,d) := by simp; omega
    rwa [Finset.card_insert_of_notMem (by simpa using e),Finset.card_singleton]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨show t ≤ e by omega,show 0+1 < t by omega,l,p,?_⟩
    change Adj (crossing t d e 0) (crossing t d e t)
    rw [v.origin,v.corner]
    decide
  refine ⟨show d ≤ e by omega,show t+1 < d by omega,p,r,?_⟩
  change Adj (crossing t d e t) (crossing t d e d)
  rw [v.corner,v.middle]
  decide


end Crossing
end CubicHP.Ratio.Slide.Board
