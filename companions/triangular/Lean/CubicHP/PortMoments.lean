module

public import CubicHP.PortGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Exact first and second moment recursions for marked directed steps. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A : Type} (G : Graph V A) (m : V × A → ℚ)

/-- Sum of marks over all directed steps, including repeated visits. -/
def tally : (n : ℕ) → V → Tape A n → ℚ
  | 0, _, _ => 0
  | n+1, v, t => m (v,t 0) + tally n (G.next v (t 0)) (Fin.tail t)

theorem tally_cons {n : ℕ} (v : V) (a : A) (t : Tape A n) :
    G.tally m (n+1) v (cons a t) = m (v,a) + G.tally m n (G.next v a) t := by
  simp only [tally,cons,Fin.cons_zero,Fin.tail_cons]

variable [Fintype A] [Nonempty A]
def first (n : ℕ) (v : V) := mean (G.tally m n v)
def second (n : ℕ) (v : V) := mean fun t => (G.tally m n v t)^2

omit [Nonempty A] in
@[simp] theorem first_zero : G.first m 0 = 0 := by
  funext v
  simp [first,tally,mean]
omit [Nonempty A] in
@[simp] theorem second_zero : G.second m 0 = 0 := by
  funext v
  simp [second,tally,mean]

theorem first_step (n : ℕ) : G.first m (n+1) = density m + G.step (G.first m n) := by
  funext v
  unfold first
  rw [by_first]
  simp only [tally_cons,avg_add,mean_const]
  rfl

variable [Fintype V]

theorem expected (n : ℕ) : mean (G.first m n) = (n:ℚ) * mean (density m) := by
  induction n with
  | zero => simp [mean]
  | succ n ih =>
    rw [first_step,show ∀ f g : V → ℚ, mean (f+g) = mean f + mean g from avg_add,
      stationary,ih]
    push_cast
    ring

theorem moment_step (bin : ∀ e, m e ^ 2 = m e) (sym : ∀ e, m (G.turn e) = m e) (n : ℕ) :
    mean (G.second m (n+1)) =
      mean (density m) + 2 * mean (fun v => density m v * G.first m n v) + mean (G.second m n) := by
  have h (v : V) : G.second m (n+1) v =
      density m v + 2 * (mean fun a => m (v,a)*G.first m n (G.next v a)) +
        G.step (G.second m n) v := by
    unfold second
    rw [by_first]
    simp only [tally_cons,add_sq,bin,avg_add,mean_const,mul_assoc,avg_mul]
    rfl
  rw [funext h]
  simp only [avg_add,avg_mul,G.incoming_mean m sym,G.stationary]

end Graph

end CubicHP.PortWalk
