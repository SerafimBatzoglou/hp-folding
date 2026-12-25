module

public import FccHP.SplitMajority

/-! Charge broken links and original failures to disjoint clauses of
the expanded formula. Rounding recovers an assignment on the original variables. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

variable {b : Assignment (l*3)}

def charge (u : Occ l → Bool) (e : Port l D) := link e (u e.1)

theorem charge_inj (u : Occ l → Bool) : Function.Injective (charge (D := D) u) := by
  intro e f h
  exact (Prod.mk.inj (Sum.inr.inj ((num _ _).injective h))).1

theorem payments (F : Formula v l) (W : Wiring l D) (b : Assignment (l*3)) :
    (failed F (pull l b)).card + (broken W (pull l b)).card ≤ (failures (build F W) b).card := by
  let S := (failed F (pull l b)).image (original D)
  let T := (broken W (pull l b)).image (charge (pull l b))
  have sub : S ∪ T ⊆ failures (build F W) b := by
    intro i h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp h with s | t
    · obtain ⟨k,a,rfl⟩ := Finset.mem_image.mp s
      exact fun e => (Finset.mem_filter.mp a).2 (good_original.mp e)
    obtain ⟨e,a,rfl⟩ := Finset.mem_image.mp t
    intro ok
    rcases good_link.mp ok with q | q
    · simp at q
    exact (Finset.mem_filter.mp a).2 q.symm
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i s t
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp s
    obtain ⟨e,_,h⟩ := Finset.mem_image.mp t
    cases (num _ _).injective h
  have inj : Function.Injective (original (l := l) D) :=
    fun _ _ h => Sum.inl.inj ((num _ _).injective h)
  have t := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at t
  unfold S T at t
  rwa [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ (charge_inj _)] at t

theorem recovery (exp : Expands F W) (b : Assignment (l*3)) :
    (failures F (vote F (pull l b))).card ≤ (failures (build F W) b).card :=
  (round_bound F _).trans ((Nat.add_le_add_left (exp _) _).trans (payments F W b))

end FccHP.Clause.Split
