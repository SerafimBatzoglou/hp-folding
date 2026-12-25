module

public import FccHP.ClausePlace
public import FccHP.TorusMatching

/-! Injectivity on each coordinate of the selected rows. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {p : Fin l → Fin 3} {u w : Pair l}

theorem select_first (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) (u : Pair l) :
    scheme F (select F a p u) 0 = pair l u := by
  cases u with
  | inl x => exact choice_0 _ _ _
  | inr x => exact serve_pair (.inl rfl) _ _ _ _

theorem dest_inj (F : Formula v l) (a : Fin v → Bool) :
    Function.Injective (fun x => dest F x (a (F.name x))) := by
  intro x y h
  have e := congrArg F.name h
  simp only [dest_name] at e
  dsimp only at h
  rw [e] at h
  cases eq : a (F.name y) <;> rw [eq] at h
  · exact after_injective F h
  exact h

theorem select_second (F : Formula v l) (a : Fin v → Bool) (p : Fin l → Fin 3) :
    Function.Injective (fun u => scheme F (select F a p u) 1) := by
  have s := serve_pair (.inr rfl) F a p
  rintro (x | x) (y | y) h <;> simp only [select,choice_1,s,Equiv.apply_eq_iff_eq,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  · exact congrArg Sum.inl (dest_inj F a h)
  rw [h]

theorem select_third (h : Hits F a p) :
    Function.Injective (fun u => scheme F (select F a p u) 2) := by
  rintro (x | x) (y | y) e <;> simp only [select,choice_2,serve_alt h,Equiv.apply_eq_iff_eq,
    Prod.mk.injEq] at e
  · rw [e.1]
  · simp [e.1] at e
  · simp [← e.1] at e
  rw [place_inj p e.1]

theorem select_inj (h : Hits F a p) (d : Fin 3) :
    Function.Injective (fun u => scheme F (select F a p u) d) := by
  rcases three d with rfl | rfl | rfl
  · intro u w e
    simpa only [select_first,Equiv.apply_eq_iff_eq] using e
  · exact select_second _ _ _
  exact select_third h

end FccHP.Clause
