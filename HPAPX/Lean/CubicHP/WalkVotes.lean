module

public import CubicHP.WalkAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Deterministic plurality votes from independent lengths and initial ports. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode

variable {B X : Type} [Fintype B] [DecidableEq B]

def same (x y : B) : ℚ := if x = y then 1 else 0

theorem same_sum (x : B) : ∑ y : B, same x y = 1 := by simp [same]
theorem avg_right [Fintype X] (f : X → ℚ) (c : ℚ) :
    mean (fun x => f x * c) = mean f * c := by
  simp only [mul_comm _ c,avg_mul]

def winner (f : B → ℚ) (start : B) : List B → B
  | [] => start
  | x::xs => let y := winner f start xs
             if f y ≤ f x then x else y

omit [Fintype B] [DecidableEq B] in
theorem wins (f : B → ℚ) (s : B) (xs : List B) (x : B) (hx : x ∈ xs) :
    f x ≤ f (winner f s xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [winner]
    rcases List.mem_cons.mp hx with rfl|m
    · split <;> linarith
    have := ih m
    split <;> linarith

namespace Graph
variable {V A : Type} (G : Graph V A) (p : V → List A → B)

/-- From a central vertex, query the terminal table on the return ports. -/
def predict (v : V) (s : List A) : B := p (G.run v s).1 (G.run v s).2

variable [Fintype A]

def vote (v : V) (b : B) (i : ℕ) :=
  mean fun t : Tape A i => same (G.predict p v (List.ofFn t)) b
def support (d : ℕ) (v : V) (b : B) :=
  mean fun i : Fin (d+1) => G.vote p v b i.val
def label (o : Order B) (d : ℕ) (v : V) :=
  winner (G.support p d v) o.start o.items

variable [Nonempty A]

theorem vote_total (v : V) (i : ℕ) : ∑ b, G.vote p v b i = 1 := by
  unfold vote
  rw [mean_sum (fun b (t : Tape A i) => same (G.predict p v (List.ofFn t)) b)]
  simp only [same_sum,mean_const]

theorem best (o : Order B) (d : ℕ) (v : V) (size : Fintype.card B = 8) :
    1/8 ≤ G.support p d v (G.label p o d v) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    wins (G.support p d v) o.start o.items b (o.full b)
  change ∑ b, G.support p d v b ≤ ∑ _ : B, G.support p d v (G.label p o d v) at h
  rw [Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul] at h
  have t : ∑ b, G.support p d v b = 1 := by
    unfold support
    rw [mean_sum (fun b (i : Fin (d+1)) => G.vote p v b i.val)]
    simp only [G.vote_total,mean_const]
  rw [t] at h
  norm_num at h
  linarith
end Graph

end CubicHP.PortWalk
