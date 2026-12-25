module

public import CubicHP.StackRadix

/-! The actual one-round dimensions are computable, independently of the pending gate and decoding programs. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify PortWalk Normalize
variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}

theorem padded (h : Supplies k x p) {D : ℕ} (base : 1 < D) :
    Count k x (fun u => width D (p u)) :=
  h.rows.cover (.const k x D) (fun _ => base) (fun u => (p u).pos)

variable {D : ℕ} {B : Type} [Fintype B] [Inhabited B] [DecidableEq B]
    (N : Normalizer B D)

theorem dimensions (b : Count k x (fun u => N.n (p u))) :
    Count k x (fun u => (N.step (p u)).out.rows) ∧
    Count k x (fun u => (N.step (p u)).out.vars) := by
  constructor
  · apply (b.mul (Count.const k x (System.rowFactor N.ports triples (stretch D)))).congr
    intro u
    exact (System.rows (N.system (p u)) (Numbering.fin (N.n (p u))) N.ports triples (stretch D)).symm
  · apply (b.mul (Count.const k x (System.varFactor N.ports triples (stretch D)))).congr
    intro u
    exact (System.count_vars (N.system (p u)) (Numbering.fin (N.n (p u))) N.ports triples (stretch D)).symm

theorem fixed_dimensions (h : Count k x (fun u => (p u).rows)) :
    Count k x (fun u => (amplifier.step (p u)).out.rows) ∧
    Count k x (fun u => (amplifier.step (p u)).out.vars) :=
  dimensions fixed (p := p) (h.cover (.const k x Mix.degree)
    (fun _ => by decide +kernel) (fun u => (p u).pos))

end CubicHP.Machine.Stack.Rounds
