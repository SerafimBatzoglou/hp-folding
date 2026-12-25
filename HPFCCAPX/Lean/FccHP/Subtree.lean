module

public import FccHP.TreeBudget

/-! Pass from a set of unflagged roots to a set of unflagged
children with exactly the same degree bound. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}
variable {α β : Type} {D : ℕ} {X : Finset α} {name : α → β}
  {sym : α → Symbol r h} {gen : Rules r}
variable [DecidableEq α] [DecidableEq β]

def Copies (X : Finset α) (name : α → β) (D : ℕ) :=
  ∀ b, (X.filter (fun i => name i = b)).card ≤ D

omit [DecidableEq α] in
theorem Copies.children {δ : Type} [Fintype δ] [DecidableEq δ] {Y : Finset (α × δ)}
    (ok : Copies X name D) (sub : Y ⊆ ports X δ) : Copies Y (key name) D := by
  intro b
  refine le_trans ?_ (ok b.1)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x m
    obtain ⟨inY,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (sub inY)).1,congrArg Prod.fst e⟩
  · intro x m y n eq
    exact Prod.ext eq (congrArg (@Prod.snd β δ)
      ((Finset.mem_filter.mp m).2.trans (Finset.mem_filter.mp n).2.symm))

theorem launch {sym : α → Symbol r (i+1)} (p : Positions α r (i+1))
    (big : Large r) (exp : Expansive gen (i+1)) (copies : Copies X name D)
    (ok : DistinctNearby X p.origin sym name (scale r (i+1))) :
    ∃ Y : Finset (α × Port r i), Y ⊆ ports X (Port r i) ∧
      Copies Y (key name) D ∧
      DistinctNearby Y p.children.origin (gen i ∘ key sym) (key name) (scale r i) ∧
      (X.card*arity r i-Y.card)*2^(rate r i) ≤ X.card*arity r i*(16*D) := by
  have all := level_bound ok p.record copies (exp i (Nat.lt_succ_self i))
    (big.at_level i).volume (fun x _ => p.reach x) (big.inclusion i)
  obtain ⟨sub,distinct,bound⟩ := all
  rw [Fintype.card_fin] at bound
  exact ⟨_,sub,copies.children sub,distinct,bound⟩

end FccHP.Coding
