module

public import CubicHP.WalkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Bounded prediction tables with explicit default padding, including the empty prediction. -/
@[expose] public section
namespace CubicHP.PortWalk

abbrev Table (A B : Type) (d : ℕ) := Fin (d+1) → Tape A d → B
variable {V A B : Type} [Inhabited A] {d : ℕ}

def fetch (u : Table A B d) (s : List A) :=
  u ⟨min d s.length, by omega⟩ (fun i => s.getD i.val default)

def read (y : V → Table A B d) (v : V) := fetch (y v)

theorem pad (s : List A) (h : s.length ≤ d) :
    (List.ofFn (fun i : Fin d => s.getD i.val default)).take (min d s.length) = s := by
  apply List.ext_getElem
  · simp [h]
  intro i _ hi
  simp only [List.getElem_take,List.getElem_ofFn,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

namespace Graph
variable (G : Graph V A)

def honest (d : ℕ) (x : V → B) (v : V) : Table A B d :=
  fun i l => x (G.run v ((List.ofFn l).take i.val)).1

theorem fetch_honest (x : V → B) (v : V) (s : List A) (h : s.length ≤ d) :
    fetch (G.honest d x v) s = x (G.run v s).1 := by
  simp only [fetch,honest,pad s h]

theorem read_right (x : V → B) (v : V) (l : List A) (s : Split d) (h : s.1.val < l.length) :
    fetch (G.honest d x (G.arrive v l (index s).val)) (G.after v l s.1.val s.2.val).2 =
      x (G.turn (G.atStep v l s.1.val)).1 := by
  rw [index, G.arrive_split _ _ _ _ h]
  unfold after
  rw [G.fetch_honest,reverse]
  · simp [length_run]
    omega

end Graph

end CubicHP.PortWalk
