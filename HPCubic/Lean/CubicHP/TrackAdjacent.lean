module

public import CubicHP.TrackExchange

/-! Adjacent crossings. The last two potential contacts use the
two neighbors of the deleted marker, one below and one to its right. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def adjacentFront (t u : ℕ) :=
  Double.join (arch 0 0 0 1 0 0 t) t (arch (-1) 1 (-1) 2 0 (t+1) (u-1))

def adjacent (t u c d : ℕ) := extendTurn (adjacentFront t u) (u-1) c d

structure Adjacent (t u c d : ℕ) : Prop where
  pre : 3 ≤ t
  first : t%2 = 1
  gap : t+3 ≤ u
  even : u%2 = 0
  step : u < c
  second : c%2 = 1
  post : c+3 ≤ d
  last : d%2 = 0

def Additional (u c d : ℕ) (H : ℕ → Prop) (k : ℕ) :=
  (u+1 < c ∧ H c ∧ (k ≤ 4 ∨ H (d+1) ∧ k ≤ 5)) ∨ (H (d+1) ∧ k ≤ 4)

namespace Adjacent
variable {t u c d : ℕ} (v : Adjacent t u c d)
include v

theorem front : Arc (adjacentFront t u) 0 (u-1) (0,0,0) (-1,2,0) West := by
  obtain ⟨p,a,b,e,_,_,_,_⟩ := v
  have l := arch_arc 0 0 0 1 0 (a := 0) (b := t) (by omega) (by omega) (by decide)
  have r := arch_arc (-1) 1 (-1) 2 0 (a := t+1) (b := u-1) (by omega) (by omega) (by decide)
  have g := l.chain r rfl (by decide) (by intro q x y; unfold Columns at *; omega)
  apply g.region
  intro q x
  unfold West
  simp only [Columns] at x
  omega

theorem turn : Turn (adjacentFront t u) (u-1) c d (-1,2,0) := by
  have x := v.front
  obtain ⟨p,a,b,e,l,f,r,y⟩ := v
  exact ⟨x,by decide,by omega,by omega,r,by omega⟩

theorem corner : adjacent t u c d t = (0,1,0) := by
  have := v.gap
  have := v.pre
  rw [adjacent,extendTurn,Double.join_left _ _ (by omega),adjacentFront,
    Double.join_left _ _ le_rfl]
  exact (arch_arc 0 0 0 1 0 (a := 0) (b := t) (by omega) v.first (by decide)).stop

theorem deleted : adjacent t u c d u = (0,2,0) := by
  have := v.gap
  have a := v.turn.enter
  rw [show u-1+1 = u by omega] at a
  exact a

theorem wins {H : ℕ → Prop} {k : ℕ} (a : H 0) (b : H t) (p : H u) (q : H d)
    (r : Additional u c d H k) : Wins (adjacent t u c d) (d+2) H k := by
  have o : adjacent t u c d 0 = (0,0,0) := v.turn.arc.start
  have e : adjacent t u c d c = (0,2,-1) := v.turn.top
  have y : adjacent t u c d d = diag 1 := v.turn.mid
  have z : adjacent t u c d (d+1) = (1,2,0) := v.turn.next
  have := v.pre
  have := v.gap
  have := v.step
  have := v.post
  let A := Hit (adjacent t u c d) (d+2) H
  have i : A (0,t) := by
    refine ⟨show t ≤ d+2 by omega,show 0+1 < t by omega,a,b,?_⟩
    simp only [o,v.corner]; decide
  have j : A (t,u) := by
    refine ⟨show u ≤ d+2 by omega,show t+1 < u by omega,b,p,?_⟩
    simp only [v.corner,v.deleted]; decide
  have l : A (t,d) := by
    refine ⟨show d ≤ d+2 by omega,show t+1 < d by omega,b,q,?_⟩
    simp only [v.corner,y]; decide
  have m (g : u+1 < c) (h : H c) : A (u,c) := by
    refine ⟨show c ≤ d+2 by omega,g,p,h,?_⟩
    simp only [v.deleted,e]; decide
  have n (h : H (d+1)) : A (u,d+1) := by
    refine ⟨show d+1 ≤ d+2 by omega,show u+1 < d+1 by omega,p,h,?_⟩
    simp only [v.deleted,z]; decide
  rcases r with ⟨g,h,l₀|⟨h',l₀⟩⟩|⟨h,l₀⟩
  · refine ⟨{(0,t),(t,u),(t,d),(u,c)},?_,?_⟩
    · repeat rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)]
      rw [Finset.card_singleton]; exact l₀
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [i,j,l,m g h]
  · refine ⟨{(0,t),(t,u),(t,d),(u,c),(u,d+1)},?_,?_⟩
    · repeat rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)]
      rw [Finset.card_singleton]; exact l₀
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    exacts [i,j,l,m g h,n h']
  refine ⟨{(0,t),(t,u),(t,d),(u,d+1)},?_,?_⟩
  · repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)]
    rw [Finset.card_singleton]; exact l₀
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  exacts [i,j,l,n h]

end Adjacent
end CubicHP.Ratio.Slide.Board
