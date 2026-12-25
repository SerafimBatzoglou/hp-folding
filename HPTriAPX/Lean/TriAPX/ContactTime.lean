module
public import TriAPX.PickTime

/-! Recover the actual score, deficit and candidate pairs from the
word and coordinate queries. No promise on the fold score. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem rootConflict {w : Word} (a b : Edge w) :
    ¬Disjoint (roots a) (roots b) ↔
      (root w a.1 = root w b.1 ∨ root w a.1 = root w b.2) ∨
      (root w a.2 = root w b.1 ∨ root w a.2 = root w b.2) := by
  simp only [roots,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
  tauto

theorem indexEq {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
    {i j : ∀ u, Idx (w u)} (a : Count k x (fun u => (i u).val))
    (b : Count k x (fun u => (j u).val)) : Check k x (fun u => i u = j u) :=
  (Check.eq a b).iff fun _ => Fin.ext_iff.symm

theorem Letters.shared {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {a b : ∀ u, Edge (w u)}
    (h : Letters k x w) (m : Ends k x a) (n : Ends k x b) :
    Check k x (fun u => ¬ Disjoint (roots (a u)) (roots (b u))) := by
  have p := h.rootTime m.left
  have q := h.rootTime m.right
  have s := h.rootTime n.left
  have t := h.rootTime n.right
  exact (((indexEq p s).or (indexEq p t)).or
    ((indexEq q s).or (indexEq q t))).iff fun _ => (rootConflict _ _).symm

structure Observation {U R : Type} (k : U → R) (x : U → Tape) {w : U → Word}
    (f : ∀ u, Fold (w u)) : Prop where
  text : Letters k x w
  walk : Positions k x (fun u => (f u).pos)

namespace Observation
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)}
  (h : Observation k x f)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Observation (fun v => k (g v)) z (fun v => f (g v)) :=
  ⟨h.text.pull src,h.walk.pull src⟩

theorem contacts : Pool k x (fun u => (f u).contacts) := by
  intro W g z j src idx
  have r := h.pull src
  have a := r.walk.get (fun t => (j t).1) idx.left
  have b := r.walk.get (fun t => (j t).2) idx.right
  apply ((r.text.hot idx.left).and ((r.text.hot idx.right).and
    ((a.adj b).and (Check.lt idx.left.succ idx.right)))).iff
  intro u
  rw [mem_hs,mem_hs,Fold.mem_contacts]

theorem score : Count k x (fun u => (f u).score) := h.contacts.card h.text.length

theorem loss : Count k x (fun u => deficit (f u)) :=
  ((Count.const _ _ 4).mul h.text.total).sub
    (((Count.const _ _ 2).mul h.score).add h.text.heads)

theorem candidates : Pool k x (fun u => (f u).candidates) := by
  intro W g z j src idx
  have r := h.text.pull src
  have a := r.rootTime idx.left
  have b := r.rootTime idx.right
  have m := (r.marker a).and (r.marker b)
  apply ((h.contacts W g z j src idx).and ((indexEq a b).opposite.and
    (m.and (Check.eq (r.size a) (r.size b))))).iff
  intro u
  simp only [Fold.candidates,mem_filter,roots,insert_subset_iff,singleton_subset_iff]

end Observation
end TriAPX.Program
