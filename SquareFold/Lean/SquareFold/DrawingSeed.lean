module

public import SquareFold.DrawingDouble

/-! Double openings have two distinct rungs, each with its own
unit-gap test. The optional marked pair lies strictly inside the
older cap, in either orientation. -/
@[expose] public section
namespace SquareFold.Drawing.Opening
open SquareHP Rung
open Rung.Layer (point)

variable {f k : ℕ} {a R : ℤ} {M : ℤ → Prop}

theorem three (o : Opening f (a+2)) (v u : ℤ × ℤ)
    (old : 1 < a → o.Earn R M v)
    (new : 1 < R → o.Earn R M (0,R))
    (extra : k = 0 ∨ (k = 1 ∧ 5 ≤ a ∧ o.Earn R M u))
    (h1 : (0,R) ≠ v) (h2 : k = 1 → (0,R) ≠ u) (h3 : k = 1 → v ≠ u) :
    o.Pays R M (point a + point R + k) := by
  have core : ∃ S : Finset (ℤ × ℤ), S.card = point a + k ∧ (0,R) ∉ S ∧
      ∀ z ∈ S, o.Earn R M z := by
    rcases extra with rfl|⟨rfl,ha,he⟩
    · unfold point
      split
      · exact ⟨{v},by simp,by simpa using h1,by simpa using old ‹_›⟩
      exact ⟨∅,rfl,by simp,by simp⟩
    refine ⟨{v,u},by rw [Finset.card_pair (h3 rfl),point,ite_eq_left (by omega)],
      by simp [h1,h2 rfl],?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact old (by omega)
    exact he
  obtain ⟨S,c,n,b⟩ := core
  rw [show point R = if 1 < R then 1 else 0 from rfl]
  split
  · refine ⟨insert (0,R) S,by rw [Finset.card_insert_of_notMem n]; omega,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|g
    · exact new ‹_›
    exact b _ g
  exact ⟨S,by omega,b⟩

namespace Double
variable (o : Double f a)

theorem payRight (ha : 0 < a) (hr : 0 < R) (x : M 0) (y : M (R+2)) (z : M R)
    (bonus : Bonus a (R+3) (R+a+1) M k) :
    o.toOpening.Pays R M (point a + point R + k) := by
  refine three _ (0,R+2) (R+3,R+a+1) ?_
    (fun g => o.toOpening.anchor (by omega) g x z) ?_ ?_ ?_ ?_
  · intro b
    refine ⟨Or.inl rfl,?_,le_rfl,?_,?_,?_,x,y,?_⟩
    all_goals dsimp only
    all_goals try omega
    rw [atOuter,ite_eq_left rfl,atOuter,ite_eq_right (by omega),show R+(a+2)-(R+2)=a by omega]
    exact o.edge
  · rcases bonus with h|⟨h,u,b,c⟩
    · exact Or.inl h
    refine Or.inr ⟨h,u,?_,?_,?_,?_,?_,?_,b,c,?_⟩
    all_goals dsimp only
    all_goals try omega
    rw [atOuter,ite_eq_right (by omega),atOuter,ite_eq_right (by omega),
      show R+(a+2)-(R+3)=a-1 by omega,show R+(a+2)-(R+a+1)=1 by omega]
    exact o.pair u
  all_goals simp only [ne_eq,Prod.mk.injEq]; omega

theorem payLeft (v : valid f) (ha : 0 < a) (hr : 0 < R)
    (x : M (R+a)) (y : M R) (z : M 0)
    (bonus : Bonus a (R+1) (R+a-1) M k) :
    (o.toOpening.flip v).Pays R M (point a + point R + k) := by
  refine three _ (R,R+a) (R+1,R+a-1) ?_
    (fun g => (o.toOpening.flip v).anchor (by omega) g z y) ?_ ?_ ?_ ?_
  · intro b
    refine ⟨Or.inr le_rfl,?_,?_,?_,?_,?_,y,x,?_⟩
    all_goals dsimp only
    all_goals try omega
    rw [atOuter,ite_eq_right (by omega),atOuter,ite_eq_right (by omega)]
    change Adj (reflect (o.path (a+2-(R+(a+2)-R))))
      (reflect (o.path (a+2-(R+(a+2)-(R+a)))))
    rw [show a+2-(R+(a+2)-R)=0 by omega,show a+2-(R+(a+2)-(R+a))=a by omega]
    exact reflect_step o.edge
  · rcases bonus with h|⟨h,u,b,c⟩
    · exact Or.inl h
    refine Or.inr ⟨h,u,?_,?_,?_,?_,?_,?_,b,c,?_⟩
    all_goals dsimp only
    all_goals try omega
    rw [atOuter,ite_eq_right (by omega),atOuter,ite_eq_right (by omega)]
    change Adj (reflect (o.path (a+2-(R+(a+2)-(R+1)))))
      (reflect (o.path (a+2-(R+(a+2)-(R+a-1)))))
    rw [show a+2-(R+(a+2)-(R+1))=1 by omega,show a+2-(R+(a+2)-(R+a-1))=a-1 by omega]
    exact reflect_step (adj_symm (o.pair u))
  all_goals simp only [ne_eq,Prod.mk.injEq]; omega

end Double
end SquareFold.Drawing.Opening
