module

public import CubicHP.OccurrenceCycle

/-! Cyclic list traversal reaches every occurrence with the same
    variable. This supplies the concrete successor to the graph compiler. -/
@[expose] public section
namespace CubicHP.Clause

variable {l m : ℕ} (F : Formula l m)
theorem rotate_get (v : Fin m) (j : ℕ) (hj : j < (positions F v).length) (k : ℕ) :
    (rotateAll F)^[k] (positions F v)[j] =
      (positions F v)[(j+k) % (positions F v).length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    change after F _ = _
    rw [after_eq F (List.getElem_mem _), List.next_getElem _ (once F v)]
    simp only [Nat.mod_add_mod,Nat.add_assoc]

def cycle : Cycle F where
  next := rotateAll F
  same i := (at_var F).mp (List.next_mem (positions F (F.var i)) i ((at_var F).mpr rfl))
  orbit i j e := by
    let v := F.var j
    have mi : i ∈ positions F v := (at_var F).mpr e
    have mj : j ∈ positions F v := (at_var F).mpr rfl
    obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp mi
    obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp mj
    refine ⟨(positions F v).length+b-a,?_⟩
    rw [← ea,rotate_get]
    have eq : a + ((positions F v).length+b-a) = (positions F v).length+b := by omega
    simp only [eq,Nat.add_mod_left,Nat.mod_eq_of_lt hb,eb]

end CubicHP.Clause
