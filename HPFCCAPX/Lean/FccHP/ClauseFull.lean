module

public import FccHP.ClausePorts

/-! All elements of the three parts have incident triples. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

theorem three (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by revert d; decide

theorem slots (d : Fin 3) : d = 0 ∨ ∃ b, d = slot b := by revert d; decide

theorem full (F : Formula v l) : Torus.Full (scheme F) := by
  intro d i
  by_cases h : d = 0 ∨ d = 1
  · obtain ⟨x | ⟨k,t⟩,rfl⟩ := (pair l).surjective i
    · exact ⟨choice x true,(pair_table h F x).1⟩
    rcases slots t with rfl | ⟨b,rfl⟩
    · exact ⟨special (k,0),(pair_table h F (k,0)).2.2.1⟩
    exact ⟨fill (k,0) b false,(pair_table h F (k,0)).2.2.2 b false⟩
  have e : d = 2 := by rcases three d with a | a | a <;> tauto
  obtain ⟨⟨x,b⟩,rfl⟩ := (alt l).surjective i
  exact ⟨choice x (!b),by simp [e]⟩

def hits (F : Formula v l) (d : Fin 3) (i : Fin (6*l)) :=
  Finset.univ.filter (fun j => scheme F j d = i)

theorem degree_var (F : Formula v l) (d : Fin 3) (h : d = 0 ∨ d = 1) (x : Occ l) :
    (hits F d (pair l (.inl x))).card ≤ 2 := by
  obtain ⟨y,e⟩ := moved_surjective F d x
  let u := ({choice x true,choice y false} : Finset _)
  have t : hits F d (pair l (.inl x)) ⊆ u := by
    intro i a
    rcases as_var h (Finset.mem_filter.mp a).2 with rfl | ⟨z,rfl,b⟩
    · simp [u]
    rw [moved_injective F d (b.trans e.symm)]
    simp [u]
  exact (Finset.card_le_card t).trans Finset.card_le_two

end FccHP.Clause
