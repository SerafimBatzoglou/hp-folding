module
public import TriAPX.EdgeTime

/-! Compute the exact lexicographic choice by checking minimality
against every member of a polynomially searchable pool. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {a b : ∀ u, Edge (w u)} {S : ∀ u, Finset (Edge (w u))}

theorem pickIff {w : Word} {S : Finset (Edge w)} (h : S.Nonempty) (a : Edge w) :
    (a ∈ S ∧ ∀ b, b ∈ S → rankEdge a ≤ rankEdge b) ↔ a = pickEdge S h := by
  have e := pickEdge_spec S h
  exact ⟨fun t => rank_inj (le_antisymm (t.2 _ e.1) (e.2 _ t.1)),fun t => t.symm ▸ e⟩

theorem allEdges (n : Count k x (fun u => (w u).length)) (p : ∀ u, Edge (w u) → Prop)
    (h : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ t, Edge (w (g t))),
      Fast (fun t => k (g t)) z (fun t => x (g t)) →
      Ends (fun t => k (g t)) z j →
      Check (fun t => k (g t)) z (fun t => p (g t) (j t))) :
    Check k x (fun u => ∀ j, p u j) :=
  Check.all (fun u => edgeNum (w u)) p (n.mul n)
    (fun W g z j t a => h W g z j t (Ends.index (Pins.count_from n t) a))

theorem Pool.pick (h : Pool k x S) (n : Count k x (fun u => (w u).length))
    (p : ∀ u, (S u).Nonempty) : Ends k x (fun u => pickEdge (S u) (p u)) := by
  apply Ends.index n
  apply Count.locate (fun u => edgeNum (w u)) (fun u => pickEdge (S u) (p u)) (n.mul n)
  intro W g z j src idx
  have m := Pins.count_from n src
  have d := Ends.index (a := j) m idx
  have r := d.rank m
  have a := h.pull src
  have t := allEdges m (fun t b => b ∈ S (g t) → rankEdge (j t) ≤ rankEdge b) (by
    intro L l y b v c
    exact ((a.pull v).mem c).imp
      (Check.le (Pins.count_from r v) (c.rank (Pins.count_from m v))))
  exact ((a.mem d).and t).bit fun u => decide_eq_true_iff.trans (pickIff (p (g u)) (j u)).symm

end TriAPX.Program
