module

public import FccHP.TileOrder

/-! Read back the three graph lists and the seven identical idle
lists by their original strand numbers. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}

theorem graph_ab (F : Family bits p g) (pos : 0 < bits) (L R : Equiv.Perm (Fin g)) (i : Fin g) :
    entry F pos (graphID L R i 0) = F.outerList pos ⟨(L i).val,by omega⟩ := by
  simp only [entry,Family.lists,graphID,ite_true]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp; omega),
    List.getElem_ofFn]

theorem graph_ac (F : Family bits p g) (pos : 0 < bits) (L R : Equiv.Perm (Fin g)) (i : Fin g) :
    entry F pos (graphID L R i 1) = F.centerList pos i := by
  simp only [entry,Family.lists,graphID,show (1:Fin 3) ≠ 0 by decide,ite_false,ite_true]
  rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp),
    List.getElem_ofFn]
  simp

theorem graph_bc (F : Family bits p g) (pos : 0 < bits) (L R : Equiv.Perm (Fin g)) (i : Fin g) :
    entry F pos (graphID L R i 2) = F.outerList pos ⟨g+(R i).val,by omega⟩ := by
  simp only [entry,Family.lists,graphID,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,ite_false]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp; omega),
    List.getElem_ofFn]

theorem entry_idle (F : Family bits p g) (pos : 0 < bits) (i : Fin g) (b : Fin 7) :
    entry F pos (idleID i b) = Family.idleList pos p := by
  simp only [entry,Family.lists,idleID]
  rw [List.getElem_append_right (by simp; omega),List.getElem_replicate]

end FccHP.Stack
