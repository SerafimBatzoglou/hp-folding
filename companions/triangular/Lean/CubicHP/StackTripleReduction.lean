module

public import CubicHP.StackTripleTable

/-! Polynomial-time balanced three-dimensional matching construction and decoding with the exact loss bound. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Triples

open NPComplete.CookLevin Clause Amplify

def build (p : Problem) := toData (Forms.reduced p)
abbrev Selection (p : Problem) :=
  Finset (Fin (Clause.triples (p.rows * Constraint.factor 3 + Forms.size (p.rows * Constraint.factor 3)*2)))

def recover (p : Problem) (s : Selection p) :=
  (Forms.convert p).back (assignment (Forms.reduced p) s)

abbrev Query := (p : Problem) × Selection p
def inputs (u : Query) := pairBits (problemBits u.1) (marks u.2)
def output (u : Query) := List.ofFn (recover u.1 u.2)

theorem generate : Poly problemBits encode build := by
  have h : Supplies (fun _ => ()) problemBits id := Fast.refl _ _
  exact Fast.poly () (emit (Forms.clauses h).split)

theorem parse : Poly inputs binary output := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) inputs
  have q : Supplies (fun _ => ()) inputs Sigma.fst := h.first
  have a := (Forms.clauses q).split
  have s := a.assign (s := fun u => u.2) h.second
  exact Forms.undo q (fun u => assignment (Forms.reduced u.1) u.2) s

def B := 1+6*(2*Positions.ports)

theorem reduction :
    Poly problemBits encode build ∧ Poly inputs binary output ∧
    ∀ p : Problem, Patch.Bounded (build p).atRow ∧
      (p.Sat → ∃ s, Patch.Matching (build p).atRow s ∧ s.card = (build p).side) ∧
      ∀ s, Patch.Matching (build p).atRow s →
        p.errors (recover p s) ≤ 2 * (B * ((build p).side - s.card)) := by
  refine ⟨generate,parse,fun p => ⟨degree (cycle (Forms.reduced p)),?_,?_⟩⟩
  · intro sat
    obtain ⟨x,ok⟩ := (Forms.reduction.2 p).2.1 sat
    exact Clause.complete (cycle (Forms.reduced p)) (x := x)
      (fun i => (Amplify.passes (Forms.reduced p) x i).mp (ok i))
  · intro s hs
    let y := assignment (Forms.reduced p) s
    have t := (Forms.reduction.2 p).2.2 y
    have b := Clause.loss (C := cycle (Forms.reduced p)) (Nat.le_add_right 1 _)
      (Forms.reduction.2 p).1 hs
    have e : (Forms.convert p).out.errors y = (failures (Forms.reduced p) y).card :=
      congrArg Finset.card (counted (Forms.reduced p) y)
    exact t.trans (Nat.mul_le_mul_left _ (e.le.trans b))

end CubicHP.Machine.Stack.Triples
