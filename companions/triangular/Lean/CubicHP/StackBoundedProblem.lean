module

public import CubicHP.StackSplitVote

/-! Certified bounded-occurrence conversion with total reverse computation and an absolute violation bound. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint Expansion Positions

def reduced (p : Problem) := bounded (formula p.data)

def convert (p : Problem) : Amplify.Step p where
  out := problem (reduced p) (Nat.add_pos_left (Nat.mul_pos p.pos (by decide)) _)
  back y := project (l := p.rows) (k := 3) (Edges.round (formula p.data) y)

theorem undo {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}
    (t : Supplies k x p) (y : ∀ u, Assignment ((p u).rows * Constraint.factor 3 * 3))
    (a : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Fast k x (fun u => binary (List.ofFn ((convert (p u)).back (y u)))) :=
  Literals.projection (l := fun u => (p u).rows) (m := fun u => (p u).vars) (d := 3)
    (y := fun u => Edges.round (formula (p u).data) (y u)) t.vars
    ((clauses t).unsplit (y := y) a)

theorem machines : Rounds.Machines convert := by
  constructor
  · apply Fast.poly ()
    have h : Supplies (fun _ => ()) problemBits id := Fast.refl _ _
    exact (clauses h).split.supply
  · apply Fast.poly ()
    have h := Fast.refl (fun _ => ()) (Rounds.encode convert)
    have t : Supplies (fun _ => ()) (Rounds.encode convert) Sigma.fst := h.first
    exact undo t (fun u => u.2) h.second

theorem reduction :
    Rounds.Machines convert ∧ ∀ p : Problem,
      Clause.Bounded (reduced p) (1+6*(2*ports)) ∧
      (p.Sat → (convert p).out.Sat) ∧
      ∀ y, p.errors ((convert p).back y) ≤ 2 * (convert p).out.errors y := by
  refine ⟨machines,fun p => ?_⟩
  have a := (local_bounds Mix.family (formula p.data) Mix.family_ok).expands
  refine ⟨a.bound,?_,?_⟩
  · rintro ⟨x,ok⟩
    have b := (globalEdges Mix.family (formula p.data)).complete (Constraint.complete p.data x ok)
    exact ⟨_,fun i => (Amplify.passes (reduced p) _ i).mpr (b i)⟩
  · intro y
    have b := Constraint.loss p.data (Edges.round (formula p.data) y)
    have c := a.loss y
    exact (b.trans c).trans_eq
      (congrArg (fun s => 2 * Finset.card s) (Amplify.counted (reduced p) y).symm)

end CubicHP.Machine.Stack.Forms
