module

public import CubicHP.WalkVotes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Factor the credit of one split into independent prediction probabilities at its two ends. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A B : Type} [DecidableEq B] [Inhabited A]
  (G : Graph V A) (p : V → List A → B) (x : V → B) (m : V × A → ℚ)

/-- A counted split requires two correct predictions of the decoded symbols. -/
def credit (v : V) (l : List A) (i j : ℕ) :=
  let e := G.atStep v l i
  let u := G.after v l i j
  m e * (same (p v (l.take i)) (x e.1) *
    same (p u.1 u.2) (x (G.turn e).1))

def joint (v : V) (s : List A) (a : A) (t : List A) :=
  m (v,a) * (same (G.predict p v s) (x v) *
    same (G.predict p (G.next v a) t) (x (G.next v a)))

theorem credit_split (v : V) (s : List A) (a : A) (t r : List A) (i j : ℕ)
    (hi : s.length = i) (hj : t.length = j) :
    G.credit p x m v (s ++ a::(t++r)) i j =
    G.joint p x m (G.run v s).1 (G.run v s).2 a t := by
  unfold credit
  rw [G.at_append _ _ _ _ _ hi,G.after_append _ _ _ _ _ _ _ hi hj]
  simp only [joint,predict,G.reverse,← hi,List.take_left,next]

variable [Fintype V] [Fintype A]

theorem expose {i j n : ℕ} (h : i+j < n) :
    (mean fun v => mean fun l : Tape A n => G.credit p x m v (List.ofFn l) i j) =
      mean fun v => mean fun s : Tape A i => mean fun a => mean fun t : Tape A j =>
        G.joint p x m v (List.ofFn s) a (List.ofFn t) := by
  let f := fun v s => mean fun a => mean fun t : Tape A j => G.joint p x m v s a (List.ofFn t)
  refine Eq.trans ?_ (G.reverse_prefix (i := i) f)
  congr 1
  funext v
  rw [avg_split h (fun l => G.credit p x m v l i j)]
  simp only [G.credit_split p x m _ _ _ _ _ i j List.length_ofFn List.length_ofFn,
    mean_const]
  rfl

theorem independent {i j n : ℕ} (h : i+j < n) :
    (mean fun v => mean fun l : Tape A n => G.credit p x m v (List.ofFn l) i j) =
      mean fun e : V × A => m e * (G.vote p e.1 (x e.1) i *
        G.vote p (G.turn e).1 (x (G.turn e).1) j) := by
  rw [G.expose p x m h,mean_pair (fun e : V × A => m e * (_ * _))]
  congr 1
  funext v
  rw [avg_flip]
  simp only [joint,avg_mul,avg_right,vote,next]

end Graph

end CubicHP.PortWalk
