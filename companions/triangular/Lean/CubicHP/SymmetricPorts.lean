module

public import CubicHP.PaddedPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Choose the orientation uniformly and reverse both the move and its predicate. -/
@[expose] public section
namespace CubicHP.Normalize

open Mix LongCode PortWalk
variable {V A B : Type}

theorem avg_bool (f : Bool → ℚ) : mean f = (f true + f false)/2 := by
  simp [mean]

structure Directed (V A B : Type) where
  move : Equiv.Perm (V × A)
  rel : V × A → LongCode.Word (Pair B)

namespace Directed
variable (D : Directed V A B)
def game : Game V (V × A) B :=
  ⟨Prod.fst,fun e => (D.move e).1,D.rel⟩

def rotate : V × Bool × A → V × Bool × A
  | (v,true,a) => ((D.move (v,a)).1,false,(D.move (v,a)).2)
  | (v,false,a) => ((D.move.symm (v,a)).1,true,(D.move.symm (v,a)).2)

theorem twice : Function.Involutive D.rotate := by
  rintro ⟨v,_|_,a⟩ <;> simp [rotate]

def relation : V × Bool × A → LongCode.Word (Pair B)
  | (v,true,a) => D.rel (v,a)
  | (v,false,a) => fun p => D.rel (D.move.symm (v,a)) p.swap

def undirected : PortWalk.System V (Bool × A) B where
  graph := ⟨D.twice.toPerm _,D.twice⟩
  rel := D.relation
  reverse := by
    rintro ⟨v,_|_,a⟩ x y
    all_goals simp [Function.Involutive.toPerm,rotate,relation]

theorem valid (x : V → B) (h : D.game.Valid x) : D.undirected.base.Valid x := by
  rintro ⟨v,_|_,a⟩
  · have g := h (D.move.symm (v,a))
    simp only [game,Equiv.apply_symm_apply] at g
    exact g
  · exact h (v,a)

variable [Fintype V] [Fintype A]
theorem same_error (x : V → B) : D.undirected.base.error x = D.game.error x := by
  let f := fun e => cost (D.rel e (x e.1,x (D.move e).1)) 1
  let g := fun (e : V × Bool × A) =>
    cost (D.relation e (x e.1,x (D.rotate e).1)) 1
  have backward (v : V) (a : A) : g (v,false,a) = f (D.move.symm (v,a)) := by
    simp [g,f,relation,rotate]
  have forward (v : V) (a : A) : g (v,true,a) = f (v,a) := rfl
  have r := mean_perm D.move.symm f
  rw [mean_pair,mean_pair f] at r
  change mean g = mean f
  rw [mean_pair,mean_pair f]
  simp only [mean_pair,avg_bool,forward,backward,div_eq_mul_inv,PortWalk.avg_right,avg_add]
  linarith

end Directed

end CubicHP.Normalize
