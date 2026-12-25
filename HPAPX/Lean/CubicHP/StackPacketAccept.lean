module

public import CubicHP.StackPacketBinding

/-! The two binding tests and three endpoint equalities of the original packet decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

def hit (z : Plan) (y : Fold z.word) (u p q : Packet z) :=
  @decide _ (Graph.acceptsDecidable z.graph.edges z.name z.pos y u p q)

theorem accepts (t : Layout k x d) (h : Walks.Access k x f)
    (i : Index k x d a) (j : Index k x d b) (l : Index k x d c) :
    Fast k x (fun u => [hit (d u) (f u) (a u) (b u) (c u)]) := by
  have ab := binding t h i j .AB
  have bc := binding t h i l .BC
  have m := t.equal j i (some .AB) none false false
  have n := t.equal j l (some .AB) (some .BC) true false
  have q := t.equal l i (some .BC) none true true
  apply (ab.andBits (bc.andBits (m.andBits (n.andBits q)))).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq]
  rfl

open Amplify

def order (d : Plan) := (Numbering.fin d.graph.n).pair (Numbering.fin d.M)

theorem listed (z : Plan) : Lists (order z) (packetList z.graph.n z.M) :=
  (Lists.fin _).pair (Lists.fin _)

theorem Index.rank (i : Index k x d a) (t : Tags k x d) :
    Count k x (Games.atIndex (fun u => order (d u)) a) :=
  i.packet.add (t.packets.mul i.edge)

theorem split (t : Tags k x d)
    (i : Count k x (Games.atIndex (fun u => order (d u)) a)) :
    Index k x d a := by
  have q := Count.split_pair (i := fun u => finProdFinEquiv (a u)) i t.packets
  simp only [Equiv.symm_apply_apply] at q
  exact ⟨q.1,q.2⟩

end CubicHP.Machine.Stack.Slices
