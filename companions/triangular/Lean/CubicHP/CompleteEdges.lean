module

public import CubicHP.Matched
public import Mathlib.Logic.Equiv.Basic

/-! Complete each of the two partial correspondences on packed AC
    indices to a full permutation, without losing any matched edge. -/
@[expose] public section
namespace CubicHP.Build

theorem complete {α β : Type} [DecidableEq α] [DecidableEq β] (p : Finset α)
    (x y : α → β) (fx : Set.InjOn x ↑p) (fy : Set.InjOn y ↑p) :
    ∃ σ : Equiv.Perm β, ∀ t ∈ p, σ (x t) = y t := by
  induction p using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a p fresh ih =>
    have sub : (↑p : Set α) ⊆ ↑(insert a p : Finset α) :=
      fun _ m => Finset.mem_insert_of_mem m
    obtain ⟨σ,good⟩ := ih (fx.mono sub) (fy.mono sub)
    refine ⟨σ.trans (Equiv.swap (σ (x a)) (y a)),?_⟩
    intro t ht
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp ht with rfl|m
    · exact Equiv.swap_apply_left _ _
    · have ha : a ∈ insert a p := Finset.mem_insert_self _ _
      have ne : t ≠ a := fun eq => fresh (eq ▸ m)
      have u : σ (x t) ≠ σ (x a) := fun eq => ne (fx ht ha (σ.injective eq))
      have v : σ (x t) ≠ y a := fun eq => ne (fy ht ha ((good t m).symm.trans eq))
      exact (Equiv.swap_apply_of_ne_of_ne u v).trans (good t m)

end CubicHP.Build
namespace CubicHP.Graph
open Build
variable {g : ℕ} {G : Graph g} {p : Finset (EdgeTriple g)}

theorem Packing.permutations (pack : G.Packing p) :
    ∃ σ τ : Equiv.Perm (Fin g), ∀ t ∈ p, σ t.1 = t.2.1 ∧ τ t.1 = t.2.2 := by
  obtain ⟨σ,h⟩ := complete _ _ _ pack.ac pack.ab
  obtain ⟨τ,k⟩ := complete _ _ _ pack.ac pack.bc
  exact ⟨σ,τ,fun t ht => ⟨h t ht,k t ht⟩⟩

end CubicHP.Graph
