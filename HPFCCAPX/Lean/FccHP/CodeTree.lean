module

public import FccHP.LeafJoin

/-! Multilevel collision bound with complete address recovery.
The explicit expansion premise is only needed up to the chosen height. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}
variable {α β : Type} {D : ℕ} {X : Finset α} {name : α → β}
  {sym : α → Symbol r h} {gen : Rules r}
variable [DecidableEq α] [DecidableEq β]

theorem tree (gen : Rules r) (big : Large r) (h : ℕ) (exp : Expansive gen h)
    {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α) (p : Positions α r h)
    (sym : α → Symbol r h) (name : α → β) (D : ℕ) (copies : Copies X name D)
    (ok : DistinctNearby X p.origin sym name (scale r h)) :
    ∃ A : Finset (α × Address r h), A ⊆ ports X (Address r h) ∧
      Leaves gen p sym name A ∧ Budget r h D (X.card*packets r h) A.card := by
  induction h generalizing α β with
  | zero =>
    refine ⟨ports X (Address r 0),Finset.Subset.refl _,?_,?_⟩
    · rintro ⟨x,a⟩ m ⟨y,b⟩ n near eq
      have e : ∀ j : Address r 0, j = first r 0 :=
        fun j => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      rw [e a,e b] at near eq ⊢
      exact Prod.ext (ok x (Finset.mem_product.mp m).1 y (Finset.mem_product.mp n).1 near eq) rfl
    · simp [Budget,ports,Address]
  | succ i ih =>
    obtain ⟨Y,sub,rep,agree,loss⟩ := launch p big exp copies ok
    obtain ⟨A,inside,good,budget⟩ := ih (fun j hj => exp j (by omega))
      Y p.children (gen i ∘ key sym) (key name) rep agree
    refine ⟨A.image flatten,flatten_sub sub inside,good.join,?_⟩
    have le := Finset.card_le_card sub
    rw [ports,Finset.card_product,Finset.card_univ,Fintype.card_fin] at le
    rw [Finset.card_image_of_injective _ flatten_inj,packets,← Nat.mul_assoc]
    exact Budget.step big le loss budget

end FccHP.Coding
