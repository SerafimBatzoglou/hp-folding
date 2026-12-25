module

public import FccHP.SplitClauses

/-! A port gives one outgoing and two incoming slots of each sign.
The inverse permutation lists all incoming slots without a degree oracle. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

def locate (W : Wiring l D) (x : Occ l) :
    Unit ⊕ (Fin D × Bool × Fin 3) → Occ (count D l)
  | .inl _ => (original D x.1,x.2)
  | .inr (i,t,d) => (link (if d = 0 then (x,i) else W.symm (x,i)) t,d)

theorem locate_covers (W : Wiring l D) {s : Occ (count D l)}
    (h : (build F W).name s = var x) : ∃ z, locate W x z = s := by
  obtain ⟨k,d⟩ := s
  rcases cases_clause k with ⟨j,rfl⟩ | ⟨e,t,rfl⟩
  · rw [original_name] at h
    obtain rfl : (j,d) = x := (positions l).symm.injective h
    exact ⟨.inl (),rfl⟩
  rw [link_name] at h
  obtain rfl : (if d = 0 then e.1 else (W e).1) = x := (positions l).symm.injective h
  by_cases q : d = 0
  · exact ⟨.inr (e.2,t,d),by simp [locate,q]⟩
  exact ⟨.inr ((W e).2,t,d),by simp [locate,q]⟩

theorem bounded (F : Formula v l) (W : Wiring l D) : Bounded (build F W) (1+6*D) := by
  intro i
  obtain ⟨x,rfl⟩ := (positions l).symm.surjective i
  have sub : fiber (build F W) (var x) ⊆ Finset.univ.image (locate W x) := by
    intro s hs
    obtain ⟨z,t⟩ := locate_covers W (Finset.mem_filter.mp hs).2
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,t⟩
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans (by simp [Nat.mul_comm])

end FccHP.Clause.Split
