module

public import CubicHP.PortHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Reversal bijection for the full prefix, including incoming port indices. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A : Type} (G : Graph V A)

/-- The output lists the ports for the return journey, in travel order. -/
def run (v : V) : List A → V × List A
  | [] => (v,[])
  | a::t =>
    let u := run (G.next v a) t
    (u.1,u.2 ++ [G.incoming v a])

theorem length_run (v : V) (t : List A) : (G.run v t).2.length = t.length := by
  induction t generalizing v with
  | nil => rfl
  | cons a t ih => simp [run,ih]

theorem run_append (v : V) (s t : List A) : G.run v (s++t) =
    let u := G.run v s
    let w := G.run u.1 t
    (w.1,w.2 ++ u.2) := by
  induction s generalizing v with
  | nil => simp [run]
  | cons a s ih => simp [run,ih,List.append_assoc]

theorem reverse (v : V) (s : List A) :
    G.run (G.run v s).1 (G.run v s).2 = (v,s) := by
  induction s generalizing v with
  | nil => rfl
  | cons a t ih =>
    have e : (G.next (G.next v a) (G.incoming v a),
        G.incoming (G.next v a) (G.incoming v a)) = (v,a) := G.twice _
    simp only [Prod.mk.injEq] at e
    simp only [run,run_append,ih,e.1,e.2,List.nil_append,List.cons_append]

def traverse (n : ℕ) (w : V × Tape A n) : V × Tape A n :=
  let u := G.run w.1 (List.ofFn w.2)
  (u.1, fun i => u.2.get ⟨i.val, by simp [u,length_run]⟩)

theorem traverse_eq {n : ℕ} (w : V × Tape A n) :
    ((G.traverse n w).1,List.ofFn (G.traverse n w).2) = G.run w.1 (List.ofFn w.2) := by
  apply Prod.ext
  · rfl
  simp only [traverse]
  let u := G.run w.1 (List.ofFn w.2)
  have e : u.2.length = n := by simp [u,length_run]
  exact (List.ofFn_congr e u.2.get).symm.trans (List.ofFn_get _)

theorem invol {n : ℕ} (w : V × Tape A n) :
    G.traverse n (G.traverse n w) = w := by
  let read (q : V × Tape A n) := (q.1,List.ofFn q.2)
  have inj : Function.Injective read := fun _ _ h =>
    Prod.ext (congrArg (Prod.fst (β := List A)) h)
      (List.ofFn_injective (congrArg (Prod.snd (α := V)) h))
  apply inj
  have eq := G.traverse_eq w
  exact (G.traverse_eq _).trans ((congrArg (fun u => G.run u.1 u.2) eq).trans (G.reverse _ _))

def perm (n : ℕ) : Equiv.Perm (V × Tape A n) :=
  ⟨G.traverse n,G.traverse n,G.invol,G.invol⟩

end Graph

end CubicHP.PortWalk
