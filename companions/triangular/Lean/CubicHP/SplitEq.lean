module

public import CubicHP.SplitCount

/-! The two implications force equality. A cut edge supplies
    an explicit violated comparison at the sign opposite its source. -/
@[expose] public section
namespace CubicHP.Clause.Edges
variable {l m e : ℕ} {F : Formula l m} (E : Edges F e)

def extend (F : Formula l m) (a : Assignment m) (i : Fin (l*3)) := a (F.var (index.symm i))

theorem complete {a : Assignment m} (ok : ∀ c, TrueAt F a c) :
    ∀ c, TrueAt E.splitFormula (extend F a) c := by
  intro c
  obtain ⟨d,rfl⟩ := block.surjective c
  rcases d with d|⟨j,b⟩
  · obtain ⟨i,h⟩ := ok d
    exact ⟨i,by simp [show block (.inl d) = original (e := e) d from rfl,
      old_var,old_sign,extend,h]⟩
  · change TrueAt E.splitFormula (extend F a) (extra l j b)
    by_cases h : a (F.var (E.src j)) = b
    · exact ⟨0,by simp [new_var,new_sign,extend,h]⟩
    · refine ⟨1,?_⟩
      simp only [new_var,new_sign,show (1 : Fin 3) ≠ 0 by decide,↓reduceIte,
        extend,Equiv.symm_apply_apply,← E.same]
      exact alternative _ _ (by rwa [involutive])

variable (y : Assignment (l*3))

def broken := Finset.univ.filter (fun j => y (index (E.src j)) ≠ y (index (E.dst j)))
def wrong (j : Fin e) := extra l j (neg (y (index (E.src j))))

theorem mismatch : (E.broken y).card ≤ (failures E.splitFormula y).card := by
  refine Finset.card_le_card_of_injOn (E.wrong y) ?_ ?_
  · intro j m
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨k,h⟩
    rw [wrong,new_var,new_sign] at h
    split at h
    · exact other _ h
    · rw [involutive] at h
      exact (Finset.mem_filter.mp m).2 h.symm
  · intro i _ j _ e
    exact congrArg Prod.fst (Sum.inr.inj (block.injective e))

end CubicHP.Clause.Edges
