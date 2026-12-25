module

public import CubicHP.StackPacketAccess

/-! Read the whole tag of an endpoint and compare tags as functions at every position. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

theorem Tags.take {W : Type} {y : W → Tape} (t : Tags k x d)
    (g : W → U) (h : Fast (fun w => k (g w)) y (fun w => x (g w))) :
    Tags (fun w => k (g w)) y (fun w => d (g w)) where
  graph := h.trans (Fast.pull t.graph g)
  packets := h.trans (t.packets.pull g)
  width := h.trans (t.width.pull g)
  letter V j z p i q r src idx num :=
    t.letter V (g ∘ j) z p i q r (src.trans (h.pull j)) idx num

theorem Layout.take {W : Type} {y : W → Tape} (t : Layout k x d)
    (g : W → U) (h : Fast (fun w => k (g w)) y (fun w => x (g w))) :
    Layout (fun w => k (g w)) y (fun w => d (g w)) where
  toTags := t.toTags.take g h
  dataPos V j z p q src idx := t.dataPos V (g ∘ j) z p q (src.trans (h.pull j)) idx
  returnPos V j z p src idx := t.returnPos V (g ∘ j) z p (src.trans (h.pull j)) idx

theorem Tags.equal (t : Tags k x d) (i : Index k x d a) (j : Index k x d b)
    (s r : Option Side) (e l : Bool) :
    Fast k x (fun u => [decide ((d u).tag s e (a u) = (d u).tag r l (b u))]) := by
  let p := fun u z => (d u).tag s e (a u) z = (d u).tag r l (b u) z
  have same : Fast k x (fun u => [decide (∀ z, p u z)]) := by
    apply Fast.allFin t.width p
    intro W g y z src idx
    have m := t.letter W g y (fun w => a (g w)) z s e src (i.take g src) idx
    have n := t.letter W g y (fun w => b (g w)) z r l src (j.take g src) idx
    exact ((Selects.bit m).pair (Selects.bit n)).truth (fun q => decide (q.1 = q.2))
  apply same.congr
  intro u
  simp only [List.cons.injEq,and_true,decide_eq_decide,p]
  exact funext_iff.symm

end CubicHP.Machine.Stack.Slices
