module

public import CubicHP.TrackTurnPay

/-! Exchange. The first intermediate H lands on the ground corner
and the second one directly beneath the next ground column. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def exchangeFront (u t : ℕ) :=
  Double.join (Double.join (ramp u) u (zig (-1) 1 (-1) 0 (u+1) (t-1))) (t-1)
    (fun _ => (0,1,0))

def exchange (u t c d : ℕ) := extendTurn (exchangeFront u t) t c d

structure Exchange (u t c d : ℕ) : Prop where
  room : 2 ≤ u
  even : u%2 = 0
  pre : u+3 ≤ t
  first : t%2 = 1
  gap : t+2 ≤ c
  second : c%2 = 1
  post : c+3 ≤ d
  last : d%2 = 0

variable {u t c d : ℕ}

theorem ramp_arc (p : 2 ≤ u) (e : u%2 = 0) :
    Arc (ramp u) 0 u (0,0,0) (0,1,-1) (fun q =>
      X q = 0 ∧ (Y q = 0 ∧ Z q ≤ 0 ∨ Y q = 1 ∧ Z q ≤ -1)) := by
  have v := ramp_run e
  refine ⟨⟨Nat.zero_le _,?_,fun _ _ => v.step _,fun _ _ l _ _ => v.simple _ l _⟩,?_,?_⟩
  · intro i _ l
    unfold ramp
    split <;> simp [X,Y,Z]
    omega
  · simp [ramp]
  simp [ramp,show ¬u ≤ u/2 by omega]

namespace Exchange
variable (v : Exchange u t c d)
include v

theorem front : Arc (exchangeFront u t) 0 t (0,0,0) (0,1,0) West := by
  obtain ⟨a,b,p,q,_,_,_,_⟩ := v
  have z := zig_arc (-1) 1 (-1) 0 (a := u+1) (b := t-1) (by omega) (by omega) (by decide)
  have g := (ramp_arc a b).chain z rfl (by decide) (by
    intro r l h; have := h.1; omega)
  have k := g.chain (Arc.one t (0,1,0)) (by omega) (by decide) (by
    intro r l e
    rw [e] at l
    rcases l with l|l
    · simp [X,Y,Z] at l
    have := l.1
    contradiction)
  apply k.region
  intro r h
  unfold West
  rcases h with l|rfl
  · rcases l with l|l
    · omega
    unfold Steps at l; omega
  decide

theorem turn : Turn (exchangeFront u t) t c d (0,1,0) := by
  have x := v.front
  obtain ⟨a,b,p,q,r,s,l,e⟩ := v
  exact ⟨x,by decide,by omega,by omega,l,by omega⟩

theorem corner : exchange u t c d t = (0,1,0) := by
  rw [exchange,extendTurn,Double.join_left _ _ le_rfl]
  exact v.front.stop

theorem low : exchange u t c d u = (0,1,-1) := by
  have := v.pre
  rw [exchange,extendTurn,Double.join_left _ _ (by omega),exchangeFront,
      Double.join_left _ _ (by omega),Double.join_left _ _ le_rfl]
  exact (ramp_arc v.room v.even).stop

theorem wins {H : ℕ → Prop} {k : ℕ} (a : H 0) (b : H u) (p : H t) (q : H c) (r : H d)
    (m : k ≤ 4) : Wins (exchange u t c d) (d+2) H k := by
  have o : exchange u t c d 0 = (0,0,0) := v.turn.arc.start
  have e : exchange u t c d c = (0,2,-1) := v.turn.top
  have y : exchange u t c d d = diag 1 := v.turn.mid
  have := v.room
  have := v.pre
  have := v.gap
  have := v.post
  refine ⟨{(0,t),(u,t),(u,c),(t,d)},?_,?_⟩
  · repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)]
    rw [Finset.card_singleton]
    exact m
  intro x h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨show t ≤ d+2 by omega,show 0+1 < t by omega,a,p,?_⟩
    simp only [o,v.corner]; decide
  · refine ⟨show t ≤ d+2 by omega,show u+1 < t by omega,b,p,?_⟩
    simp only [v.low,v.corner]; decide
  · refine ⟨show c ≤ d+2 by omega,show u+1 < c by omega,b,q,?_⟩
    simp only [v.low,e]; decide
  refine ⟨show d ≤ d+2 by omega,show t+1 < d by omega,p,r,?_⟩
  simp only [v.corner,y]; decide

end Exchange
end CubicHP.Ratio.Slide.Board
