module

public import CubicHP.StackPacketSearch

/-! Verify the graph endpoint equalities independently of any geometric matches. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

variable {g : U → Graphs.Data} {e : ∀ u, EdgeTriple (g u).n}
open Patches

theorem pairLeft {p : U → ℕ × ℕ} (a : Fast k x (fun u => pairBitsOf (p u))) :
    Count k x (fun u => (p u).1) := a.first

theorem pairRight {p : U → ℕ × ℕ} (a : Fast k x (fun u => pairBitsOf (p u))) :
    Count k x (fun u => (p u).2) := a.second

theorem triangle (t : Graphs.Emits k x g)
    (ac : Count k x (fun u => (e u).1.val)) (ab : Count k x (fun u => (e u).2.1.val))
    (bc : Count k x (fun u => (e u).2.2.val)) :
    Fast k x (fun u => [decide ((g u).edges.triangle (e u))]) := by
  have i := t.ac (i := fun u => (e u).1) ac
  have j := t.ab (i := fun u => (e u).2.1) ab
  have l := t.bc (i := fun u => (e u).2.2) bc
  have a := (pairLeft j).eq (pairLeft i)
  have b := (pairRight j).eq (pairLeft l)
  have c := (pairRight l).eq (pairRight i)
  apply (a.andBits (b.andBits c)).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Graph.triangle]

end CubicHP.Machine.Stack.Slices
