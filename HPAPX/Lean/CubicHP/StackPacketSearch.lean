module

public import CubicHP.StackPacketAccept

/-! Preserve Graph.extract exactly, even if several pairs of packets pass. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

open Amplify
def pairs (z : Plan) := (order z).pair (order z)
def choices (z : Plan) := (packetList z.graph.n z.M).product (packetList z.graph.n z.M)

theorem size (t : Tags k x d) :
    Count k x (fun u => (order (d u)).n) := t.graph.len.mul t.packets

theorem rank2 (t : Tags k x d) (i : Index k x d b) (j : Index k x d c) :
    Count k x (Games.atIndex (fun u => pairs (d u)) (fun u => (b u,c u))) :=
  (j.rank t).add ((size t).mul (i.rank t))

theorem split2 (t : Tags k x d) {z : ∀ u, Packet (d u) × Packet (d u)}
    (i : Count k x (Games.atIndex (fun u => pairs (d u)) z)) :
    Index k x d (fun u => (z u).1) ∧ Index k x d (fun u => (z u).2) := by
  let y := fun u => ((order (d u)).idx (z u).1,(order (d u)).idx (z u).2)
  have q := Count.split_pair (i := fun u => finProdFinEquiv (y u)) i (size t)
  simp only [Equiv.symm_apply_apply] at q
  exact ⟨split t q.1,split t q.2⟩

theorem extract (t : Layout k x d) (h : Walks.Access k x f)
    (i : Index k x d a) (j : Index k x d b) (l : Index k x d c) :
    Fast k x (fun u => [decide ((d u).graph.edges.extract (d u).name (d u).pos
      (f u) (a u) = some (b u,c u))]) := by
  apply first (v := fun u => pairs (d u)) (l := fun u => choices (d u))
    (p := fun u q => hit (d u) (f u) (a u) q.1 q.2)
    (e := fun u => (b u,c u)) (fun u => (listed (d u)).pair (listed (d u)))
    ((size t.toTags).mul (size t.toTags)) (rank2 t.toTags j l)
  intro W g z q src idx
  have m := t.take g src
  obtain ⟨v,w⟩ := split2 m.toTags (z := q) idx
  exact accepts m (h.take g src) (i.take g src) v w

end CubicHP.Machine.Stack.Slices
