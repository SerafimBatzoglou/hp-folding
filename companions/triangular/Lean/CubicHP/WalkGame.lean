module

public import CubicHP.WalkTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! The full two-endpoint relation and the honest prediction assignment. -/
@[expose] public section
namespace CubicHP.PortWalk

open LongCode CubicHP.PortWalk.Graph
structure System (V A B : Type) where
  graph : Graph V A
  rel : V × A → LongCode.Word (Pair B)
  reverse : ∀ e u v, rel (graph.turn e) (u,v) = rel e (v,u)

namespace System
variable {V A B : Type} (S : System V A B) {d : ℕ}

def base : Game V (V × A) B :=
  ⟨Prod.fst,fun e => (S.graph.turn e).1,S.rel⟩

def mark (x : V → B) (e : V × A) :=
  cost (S.rel e (x e.1,x (S.graph.turn e).1)) 1

theorem symmetric (x : V → B) (e : V × A) : S.mark x (S.graph.turn e) = S.mark x e := by
  simp only [mark,S.graph.twice,S.reverse]

theorem binary (x : V → B) (e : V × A) : S.mark x e ^ 2 = S.mark x e := by
  unfold mark cost
  split <;> norm_num

variable [Inhabited A]
def pass (v : V) (l : List A) (s : Split d) (u w : Table A B d) : Bit :=
  S.rel (S.graph.atStep v l s.1.val)
    (fetch u (l.take s.1.val),fetch w (S.graph.after v l s.1.val s.2.val).2)

def power (d : ℕ) : Game V (Trial V A (steps d)) (Table A B d) where
  src := Prod.fst
  dst w := S.graph.arrive w.1 (List.ofFn w.2.1) w.2.2.val
  rel w t := if ∀ s : Split d, index s = w.2.2 →
    S.pass w.1 (List.ofFn w.2.1) s t.1 t.2 = 1 then 1 else 0

theorem complete (d : ℕ) (x : V → B) (h : S.base.Valid x) :
    (S.power d).Valid (S.graph.honest d x) := by
  rintro ⟨v,l,k⟩
  simp only [power]
  refine ite_eq_left ?_
  rintro s rfl
  have lt : s.1.val < (List.ofFn l).length := by simp [steps]; omega
  have le : ((List.ofFn l).take s.1.val).length ≤ d := by simp; omega
  unfold pass
  rw [S.graph.read_right x v _ s lt,S.graph.fetch_honest x v _ le]
  exact h (S.graph.atStep v (List.ofFn l) s.1.val)

def rejected (y : V → Table A B d) (w : Trial V A (steps d)) :=
  cost ((S.power d).rel w (y ((S.power d).src w),y ((S.power d).dst w))) 1

theorem rejected_binary (y : V → Table A B d) (w : Trial V A (steps d)) :
    S.rejected y w ^ 2 = S.rejected y w := by
  unfold rejected cost
  split <;> norm_num
end System

end CubicHP.PortWalk
