module

public import FccHP.ClauseColumns
public import FccHP.TorusTable

/-! Classify the triples reaching each of the first two parts. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

def moved (F : Formula v l) (d : Fin 3) (x : Occ l) := if d = 0 then x else after F x

theorem moved_injective (F : Formula v l) (d : Fin 3) : Function.Injective (moved F d) := by
  intro x y h
  unfold moved at h
  split at h
  · exact h
  exact after_injective F h

theorem moved_surjective (F : Formula v l) (d : Fin 3) : Function.Surjective (moved F d) :=
  Finite.surjective_of_injective (moved_injective F d)

theorem pair_table {d : Fin 3} (h : d = 0 ∨ d = 1) (F : Formula v l) (x : Occ l) :
    scheme F (choice x true) d = pair l (.inl x) ∧
    scheme F (choice x false) d = pair l (.inl (moved F d x)) ∧
    scheme F (special x) d = pair l (.inr (x.1,0)) ∧
    ∀ r b, scheme F (fill x r b) d = pair l (.inr (x.1,slot r)) := by
  rcases h with rfl | rfl <;> simp [dest,moved]

theorem as_var {i : Fin (21*l)} {d : Fin 3} (h : d = 0 ∨ d = 1)
    (e : scheme F i d = pair l (.inl x)) :
    i = choice x true ∨ ∃ y, i = choice y false ∧ moved F d y = x := by
  rcases split_row i with ⟨y,b,rfl⟩ | ⟨y,rfl⟩ | ⟨y,r,b,rfl⟩
  · cases b
    · rw [(pair_table h _ _).2.1] at e
      exact .inr ⟨y,rfl,Sum.inl.inj ((pair _).injective e)⟩
    rw [(pair_table h _ _).1] at e
    rw [Sum.inl.inj ((pair _).injective e)]
    exact .inl rfl
  · rw [(pair_table h _ _).2.2.1] at e
    cases (pair _).injective e
  rw [(pair_table h _ _).2.2.2] at e
  cases (pair _).injective e

theorem as_private {i : Fin (21*l)} {d : Fin 3} (h : d = 0 ∨ d = 1)
    (e : scheme F i d = pair l (.inr x)) :
    (∃ y, i = special y ∧ (y.1,(0 : Fin 3)) = x) ∨
    ∃ y r b, i = fill y r b ∧ (y.1,slot r) = x := by
  rcases split_row i with ⟨y,b,rfl⟩ | ⟨y,rfl⟩ | ⟨y,r,b,rfl⟩
  · cases b
    · rw [(pair_table h _ _).2.1] at e
      cases (pair _).injective e
    rw [(pair_table h _ _).1] at e
    cases (pair _).injective e
  · rw [(pair_table h _ _).2.2.1] at e
    exact .inl ⟨y,rfl,Sum.inr.inj ((pair _).injective e)⟩
  rw [(pair_table h _ _).2.2.2] at e
  exact .inr ⟨y,r,b,rfl,Sum.inr.inj ((pair _).injective e)⟩

end FccHP.Clause
