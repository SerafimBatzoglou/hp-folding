module

public import CubicHP.Program

/-! The real compiler produces a synchronized program whenever the
    three strands have the names of one graph triangle. -/
@[expose] public section
namespace CubicHP.Build

def fire (g : Gate) := if g.hit then 4 else g.width

theorem sync_concat {α : Type} (l : List α) (u v w : α → List Gate)
    (h : ∀ i, Sync (u i) ((v i).map fire) ((w i).map fire)) :
    Sync (l.flatMap u) ((l.flatMap v).map fire) ((l.flatMap w).map fire) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_append]
    exact (h i).append ih

theorem sync_slots (a b c : Bool) (l : List (Fin 6)) :
    Sync (l.map fun j => ⟨2,supplyHit a c j⟩)
      ((l.map fun j => Gate.mk 2 (dataHit ⟨.AB,a,b⟩ j)).map fire)
      ((l.map fun j => Gate.mk 2 (dataHit ⟨.BC,b,c⟩ j)).map fire) := by
  have h : Partition a c ⟨.AB,a,b⟩ ⟨.BC,b,c⟩ :=
    (slots_iff ..).mpr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    have hits := h j
    simp only [List.map_cons]
    cases e : supplyHit a c j <;> cases f : dataHit ⟨.AB,a,b⟩ j <;>
      cases t : dataHit ⟨.BC,b,c⟩ j <;> simp [e,f,t] at hits
    · exact .quiet ih
    · exact .event .BC ih
    · exact .event .AB ih

variable {M w : ℕ}

theorem sync_names (A B C : Name M w) :
    Sync (supplyPlan A C) (data .AB A B).gates (data .BC B C).gates := by
  unfold supplyPlan schedule data
  apply sync_concat
  intro i
  simp only [packet,List.map_append]
  have pre : Sync preamble (preamble.map fire) (preamble.map fire) :=
    .quiet (.quiet (.quiet (.quiet .nil)))
  apply pre.append
  apply sync_concat
  intro j
  simpa only [List.ofFn_eq_map] using sync_slots (A i j) (B i j) (C i j) (List.finRange 6)

theorem plan_width (A C : Name M w) :
    (supplyPlan A C).map Gate.width = (idle M w).gates := by
  simp [supplyPlan,schedule,idle,packet,List.map_flatMap]

theorem triangle_program (A B C : Name M w) (pos : 0 < w) :
    Program (data .AB A B).gates (data .BC B C).gates (idle M w).gates (supply A C).gates := by
  rw [← plan_width A C]
  exact (sync_names A B C).program (supply_layout A C pos)

end CubicHP.Build
