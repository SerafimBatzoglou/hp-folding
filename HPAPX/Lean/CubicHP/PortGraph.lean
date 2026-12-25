module

public import CubicHP.GameCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Port involutions, uniform tapes and stationary transition averages. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
variable {V A X Y : Type}

theorem reindex [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℚ) :
    mean f = mean (fun x => f (e x)) := by
  simp only [mean,Fintype.card_congr e,e.sum_comp]

abbrev Tape (A : Type) (n : ℕ) := Fin n → A
def cons {n : ℕ} (a : A) (t : Tape A n) : Tape A (n+1) := Fin.cons a t

theorem by_first [Fintype A] {n : ℕ} (f : Tape A (n+1) → ℚ) :
    mean f = mean (fun a => mean fun t => f (cons a t)) := by
  rw [reindex (Fin.consEquiv fun _ => A),mean_pair]
  rfl

structure Graph (V A : Type) where
  turn : Equiv.Perm (V × A)
  twice : ∀ e, turn (turn e) = e

namespace Graph
variable (G : Graph V A)

def next (v : V) (a : A) := (G.turn (v,a)).1
def incoming (v : V) (a : A) := (G.turn (v,a)).2

variable [Fintype A]
def step (f : V → ℚ) (v : V) := mean fun a => f (G.next v a)
def density (m : V × A → ℚ) (v : V) := mean fun a => m (v,a)

variable [Fintype V]
def Mixing := ∀ f, balanced f → energy (G.step f) ≤ (9/16) * energy f

theorem flip (f : V × A → ℚ) :
    (mean fun v => mean fun a => f (G.turn (v,a))) = mean fun v => mean fun a => f (v,a) := by
  have h := mean_perm G.turn f
  rwa [mean_pair,mean_pair f] at h

variable [Nonempty A]
theorem stationary (f : V → ℚ) : mean (G.step f) = mean f := by
  have h := G.flip (fun x => f x.1)
  simp only [mean_const] at h
  exact h

omit [Nonempty A] in
theorem incoming_mean (m : V × A → ℚ) (sym : ∀ e, m (G.turn e) = m e) (f : V → ℚ) :
    (mean fun v => mean fun a => m (v,a)*f (G.next v a)) =
      mean fun v => density m v * f v := by
  have h := G.flip (fun e => m e * f e.1)
  simp only [sym] at h
  unfold next
  rw [h]
  congr 1
  funext v
  simp only [mul_comm _ (f v),avg_mul,density]

theorem step_center (f : V → ℚ) : G.step (center f) = center (G.step f) := by
  funext v
  change mean ((fun a => f (G.next v a)) - (fun _ => mean f)) = G.step f v - mean (G.step f)
  rw [mean_sub,mean_const,G.stationary]
  rfl

end Graph

end CubicHP.PortWalk
