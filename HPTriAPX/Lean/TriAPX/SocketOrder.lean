module
public import TriAPX.Escape

/-! The output order agrees with the slot permutation on both visits.
No general perimeter rearrangement is required. -/
@[expose] public section
namespace TriAPX.Exit
open Corner Strip

def corner (small : Bool) (t : ℕ) : Corner :=
  if small then
    if t = 0 then br else if t = 1 then tr else if t = 2 then tl else bl
  else
    if t = 0 then bl else if t = 1 then br else if t = 2 then tr else tl

def outX (m : ℤ) (small : Bool) (t : ℕ) := exitX m small (corner small t)

theorem sorted {m : ℤ} (h : 0 ≤ m) (small : Bool) {t u : ℕ} (lt : t < u) (b : u < 4) :
    outX m small t < outX m small u := by
  cases small <;> simp [outX,corner]
  all_goals split_ifs <;> simp [exitX] <;> omega

theorem bounds {m : ℤ} (h : 0 ≤ m) (small : Bool) (t : ℕ) :
    -2 ≤ outX m small t ∧ outX m small t ≤ m+5 := by
  unfold outX
  cases corner small t <;> cases small <;> simp [exitX] <;> omega

theorem socket {j : ℤ} (h : 0 ≤ j) (small top out : Bool) :
    walk j top small (if out then steps j else 0) =
      base (2*j+2) (corner small (Slots.port small top out)) := by
  cases small <;> cases top <;> cases out <;>
    simp [walk,turn,clock,(sockets h).1,(sockets h).2,base,corner,Slots.port] <;> omega

theorem joined {j : ℤ} (h : 0 ≤ j) (small top out : Bool) :
    (escape (2*j+2) (by omega) small (corner small (Slots.port small top out))).start =
    walk j top small (if out then steps j else 0) := by
  rw [starts,socket h]

def visit (j : ℤ) (h : 0 ≤ j) (small top : Bool) : Route where
  len := steps j
  atTime := walk j top small
  nonneg := by unfold steps; omega
  step _ := edge top small h
  simple _ u v _ w t := self_avoid top small h u v w t

theorem footprint {j : ℤ} {h : 0 ≤ j} {small top : Bool} {p : Site}
    (m : (visit j h small top).visits p) :
    -1 ≤ p.1 ∧ p.1 ≤ 2*j+2+1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 2 := by
  obtain ⟨i,u,v,rfl⟩ := m
  change i ≤ steps j at v
  obtain ⟨l,r⟩ := limits small u v
  have := location h l r
  cases top <;> simp [visit,walk,turn] <;> omega

theorem join_in {j : ℤ} (h : 0 ≤ j) (small top : Bool) :
    (escape (2*j+2) (by omega) small (corner small (Slots.port small top false))).reverse.Meets
      (visit j h small top) := by
  constructor
  · rw [Route.reverse_finish,joined h]
    rfl
  intro z l r
  rw [Route.reverse_visits] at l
  rw [Route.reverse_finish,starts]
  obtain ⟨x,y,b,t⟩ := footprint r
  exact leaves l x y b t

theorem join_out {j : ℤ} (h : 0 ≤ j) (small top : Bool) :
    (visit j h small top).Meets
      (escape (2*j+2) (by omega) small (corner small (Slots.port small top true))) := by
  have e := joined h small top true
  constructor
  · exact e.symm
  intro z l r
  obtain ⟨x,y,b,t⟩ := footprint l
  exact (leaves r x y b t).trans ((starts ..).symm.trans e)

end TriAPX.Exit
