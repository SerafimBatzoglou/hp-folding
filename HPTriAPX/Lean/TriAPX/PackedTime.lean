module
public import TriAPX.CopyAddress

/-! Write the exact replicated formula. Each literal keeps its
original sign and receives its own copy's globally ranked address. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch

namespace BatchTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, Batch (n u)} (h : BatchTime k x B)
include h
variable (G : GapParameters)

theorem move (i : ∀ u, Fin (n u)) (c : ∀ u, Fin ((G.pack (B u)).k (i u)))
    (j : ∀ u, Literal ((B u).v (i u))) (a : Count k x (fun u => (i u).val))
    (b : Count k x (fun u => (c u).val)) (t : Fast k x (fun u => literal (j u))) :
    Fast k x (fun u => literal ((G.pack (B u)).move (i u) (c u) (j u))) :=
  ((h.varIndex G).loc i c (fun u => (j u).index) a b t.first).pair t.second

theorem place (i : ∀ u, Fin (n u)) (c : ∀ u, Fin ((G.pack (B u)).k (i u)))
    (j : ∀ u, Fin ((B u).m (i u))) (a : Count k x (fun u => (i u).val))
    (b : Count k x (fun u => (c u).val)) (d : Count k x (fun u => (j u).val)) :
    Fast k x (fun u => row ((G.pack (B u)).place (i u) (c u) ((B u).F (i u) (j u)))) := by
  have s := (h.read U id x i (.refl _ _) a).get j d
  let e := fun u => (B u).F (i u) (j u)
  exact (h.move G i c (fun u => (e u).first) a b s.first).pair
    ((h.move G i c (fun u => (e u).second) a b s.second.first).pair
     (h.move G i c (fun u => (e u).third) a b s.second.second))

theorem ready : Ready k x (fun u => (G.pack (B u)).all) := by
  apply Ready.make (h.varIndex G).size (h.rowIndex G).size
  intro W f z r src idx
  have e := h.pull src
  have b := e.rowIndex G
  let d := fun w => (G.pack (B (f w))).rows.number.symm (r w)
  exact e.place G (fun w => (d w).1) (fun w => (d w).2.1) (fun w => (d w).2.2)
    (b.level r idx) (b.copy r idx) (b.localIndex r idx)

end BatchTime
end TriAPX.Program
