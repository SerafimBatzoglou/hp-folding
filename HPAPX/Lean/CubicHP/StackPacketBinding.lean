module

public import CubicHP.StackEndpointTags

/-! Test adjacency to the return visit and exclude every other supply packet. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

def linked (z : Plan) (t : Fold z.word) (p : Packet z) (side : Side) (q : Packet z) :=
  z.graph.edges.binds z.name z.pos t p side q

instance (z : Plan) (t : Fold z.word) (p : Packet z) (side : Side) (q : Packet z) :
    Decidable (linked z t p side q) := by
  unfold linked Graph.binds Graph.touches
  infer_instance

theorem touch (t : Layout k x d) (h : Walks.Access k x f)
    (i : Index k x d a) (j : Index k x d b) (s : Side) :
    Fast k x (fun u => [decide (Adj ((f u).pos ((d u).dataAt s (b u)))
      ((f u).pos ((d u).returnAt (a u))))]) :=
  (h.get (j := fun u => (d u).dataAt s (b u))
    (t.dataPos U id x b s (Fast.refl k x) j)).adj
    (h.get (j := fun u => (d u).returnAt (a u))
      (t.returnPos U id x a (Fast.refl k x) i))

theorem binding (t : Layout k x d) (h : Walks.Access k x f)
    (i : Index k x d a) (j : Index k x d b) (s : Side) :
    Fast k x (fun u => [decide (linked (d u) (f u) (a u) s (b u))]) := by
  let test := fun u (e : Fin (d u).graph.n) (l : Fin (d u).M) =>
    Adj ((f u).pos ((d u).dataAt s (b u))) ((f u).pos ((d u).returnAt (e,l))) → (e,l) = a u
  have other : Fast k x (fun u => [decide (∀ e l, test u e l)]) := by
    apply Fast.allFin t.graph.len (fun u e => ∀ l, test u e l)
    intro W g z e src idx
    have q := t.take g src
    apply Fast.allFin q.packets (fun w => test (g w) (e w))
    intro V r y l base num
    have m := base.trans (src.pull r)
    have v := t.take (g ∘ r) m
    have p := i.take (g ∘ r) m
    have atEdge : Count _ _ (fun z => (e (r z)).val) := base.trans (idx.pull r)
    have hit := touch v (h.take (g ∘ r) m) (a := fun z => (e (r z),l z))
      ⟨atEdge,num⟩ (j.take (g ∘ r) m) s
    apply Walks.implies hit
    apply ((atEdge.eq p.edge).andBits (num.eq p.packet)).congr
    intro z
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,Prod.ext_iff,Function.comp_apply]
  apply ((touch t h i j s).andBits other).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

end CubicHP.Machine.Stack.Slices
