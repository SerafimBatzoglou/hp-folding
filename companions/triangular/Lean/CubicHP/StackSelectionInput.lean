module

public import CubicHP.StackTripleReduction

/-! Run an assignment algorithm after decoding the selected matching tokens of the same input. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Triples

open NPComplete.CookLevin Amplify

abbrev Selected {U : Type} (p : U → Problem) := (u : U) × Selection (p u)

def selectionBits {U : Type} (x : U → Tape) (p : U → Problem) (q : Selected p) :=
  pairBits (x q.1) (marks q.2)

theorem withSelection {U R W : Type} {k : U → R} {x : U → Tape} {p : U → Problem}
    (h : Supplies k x p) (b : ∀ u, (p u).State → W) (out : W → Tape)
    (g : ∀ u, Selection (p u) → W)
    (e : ∀ u y, b u (recover (p u) y) = g u y)
    (a : Fast (fun q => k q.1) (Rounds.stateBits x p) (fun q => out (b q.1 q.2))) :
    Fast (fun q => k q.1) (selectionBits x p) (fun q => out (g q.1 q.2)) := by
  let z := fun q : Selected p => (⟨p q.1,q.2⟩ : Query)
  let f := fun q : Selected p => (⟨q.1,recover (p q.1) q.2⟩ : Rounds.StateInput p)
  have r := Fast.refl (fun q : Selected p => k q.1) (selectionBits x p)
  have s := r.first.trans (Fast.pull h Sigma.fst)
  have t := Fast.call (v := z) (Fast.pair s r.second) parse
  exact ((r.first.pair t).trans (a.pull f)).congr fun q => congrArg out (e q.1 q.2)

end CubicHP.Machine.Stack.Triples
