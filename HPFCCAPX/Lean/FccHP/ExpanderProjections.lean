module

public import FccHP.ExpanderEnergy

/-! A family of commuting mean-preserving orthogonal projections.
The finite energy argument will count how many directions can fix a component. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype J] [Fintype Y]

structure Projections (X I : Type) [Fintype X] where
  op : I → (X → ℚ) → X → ℚ
  preserves : ∀ i f, avg (op i f) = avg f
  sub : ∀ i f g, op i (fun x => f x - g x) = fun x => op i f x - op i g x
  commute : ∀ i j f, op i (op j f) = op j (op i f)
  twice : ∀ i f, op i (op i f) = op i f
  split : ∀ i f, energy (op i f) + energy (fun x => f x - op i f x) = energy f

namespace Projections
variable (P : Projections X I)

def residual (i : I) (f : X → ℚ) (x : X) := f x - P.op i f x

def Fixed (s : Finset I) (f : X → ℚ) := ∀ i ∈ s, P.op i f = f

def Rigid (k : ℕ) := ∀ s : Finset I, k < s.card → ∀ f, avg f = 0 → P.Fixed s f → energy f = 0

theorem split_along (a i : I) (f : X → ℚ) :
    energy (P.op i (P.op a f)) + energy (P.op i (P.residual a f)) = energy (P.op i f) := by
  unfold residual
  rw [P.sub,P.commute i a]
  exact P.split _ _

theorem fixed_op {s : Finset I} {f : X → ℚ} (h : P.Fixed s f) (a : I) :
    P.Fixed s (P.op a f) := by
  intro i m
  rw [P.commute,h i m]

theorem fixed_residual {s : Finset I} {f : X → ℚ} (h : P.Fixed s f) (a : I) :
    P.Fixed s (P.residual a f) := by
  intro i m
  unfold residual
  rw [P.sub,h i m,P.fixed_op h a i m]

end Projections

end FccHP.Expander
