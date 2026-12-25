module
public import TriAPX.ColorTime

/-! Obtain the complete drawing data for the replicated, recolored
APX instance. The palette is computed before any disk is timed. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch

def combinedHost (G : GapParameters) {n : ℕ} (B : Batch n) :=
  G.multi (G.pack B).all (B.populated (G.weights n))
    (B.ordered (G.weights n)) (G.pack B).rows.level

namespace BatchTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, Batch (n u)} (h : BatchTime k x B)
include h
variable (G : GapParameters)

theorem palette :
    Counts k x (fun u (i : Fin (Fintype.card (combinedHost G (B u)).F.DiskId)) =>
      ((combinedHost G (B u)).palette.paint i.val).val) := by
  let A := fun u => G.host (G.pack (B u)).all ((B u).populated (G.weights (n u)))
    ((B u).ordered (G.weights (n u)))
  let l := fun u => (G.pack (B u)).rows.level
  let C := fun u => (A u).colors (l u) G.positive
  have m : Counts k x (fun u i => (l u i).val) := fun _ _ _ i src a =>
    ((h.rowIndex G).pull src).level i a
  have p := levelTime (A := A) (l := l) (h.ready G) h.levels
    (fun u => G.independent (B u)) m
  intro W f z d src idx
  exact paintTime (C := fun w => C (f w)) (Pins.count_from (h.ready G).disks src)
    (.const _ _ G.period) (p.pull src) d idx

theorem drawing : Drawing k x (fun u => combinedHost G (B u)) := by
  have r := h.ready G
  have s := sizes (A := fun u => combinedHost G (B u)) r (h.tag G)
  refine ⟨⟨s,r.disks,?_⟩,r⟩
  intro W f z j src idx
  have a := h.palette G W f z (fun w => (j w).2) src idx
  have t := (h.pull src).levels.mul (.const _ _ G.period)
  exact diskScan (A := fun w => combinedHost G (B (f w))) (s.pull src)
    (.const _ _ 1) t j idx a

theorem write : Fast k x (fun u => binary (Binary.bits (G.batchWord (B u)))) :=
  (h.drawing G).write

end BatchTime
end TriAPX.Program
