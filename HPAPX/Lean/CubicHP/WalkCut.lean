module

public import CubicHP.ReverseTape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! The directed edge at each step, including the two prediction paths for a split. -/
@[expose] public section
namespace CubicHP.PortWalk

namespace Graph
variable {V A : Type} [Inhabited A] (G : Graph V A)

def atStep (v : V) (l : List A) (i : ℕ) : V × A :=
  ((G.run v (l.take i)).1,(l.drop i).headD default)

def arrive (v : V) (l : List A) (k : ℕ) := (G.run v (l.take (k+1))).1

def after (v : V) (l : List A) (i j : ℕ) :=
  G.run (G.turn (G.atStep v l i)).1 ((l.drop (i+1)).take j)

theorem arrive_split (v : V) (l : List A) (i j : ℕ) (h : i < l.length) :
    G.arrive v l (i+j) = (G.after v l i j).1 := by
  unfold arrive
  rw [show i+j+1 = i+(j+1) by omega,List.take_add,← List.getElem_cons_drop h,
    List.take_succ_cons,run_append]
  simp only [run,after,atStep,← List.getElem_cons_drop h,List.headD_cons,next]

theorem tally_sum (m : V × A → ℚ) {n : ℕ} (v : V) (t : Tape A n) :
    G.tally m n v t = ∑ i : Fin n, m (G.atStep v (List.ofFn t) i.val) := by
  induction n generalizing v with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,Fin.sum_univ_succ,List.ofFn_succ]
    simp only [Fin.val_zero,Fin.val_succ,atStep,List.take_zero,List.drop_zero,
      List.headD_cons,run,List.take_succ_cons,List.drop_succ_cons]
    rfl

theorem at_append (v : V) (p q : List A) (a : A) (i : ℕ) (hi : p.length = i) :
    G.atStep v (p ++ a::q) i = ((G.run v p).1,a) := by
  simp only [atStep,← hi,List.take_left,List.drop_left,List.headD_cons]

theorem after_append (v : V) (p q r : List A) (a : A) (i j : ℕ)
    (hi : p.length = i) (hj : q.length = j) :
    G.after v (p ++ a::(q++r)) i j = G.run (G.next (G.run v p).1 a) q := by
  unfold after
  rw [at_append _ _ _ _ _ _ hi]
  simp [List.drop_append,← hi,← hj,next,List.drop_eq_nil_of_le]

end Graph

end CubicHP.PortWalk
