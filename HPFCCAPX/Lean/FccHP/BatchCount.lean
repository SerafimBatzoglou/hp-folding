module

public import FccHP.BatchMerge

/-! Additivity of the missing triangle count, with no division. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding
variable {I : Type} {s t : I → ℕ} {g n D : ℕ}
  {B : ∀ i, Tripartite (Fin (t i)) (s i)}
  {E : (Σ i, Fin (s i)) ≃ Fin g} {V : (Σ i, Fin (t i)) ≃ Fin n}
  {i j : I} {x y z : Fin (s i)}

variable [Fintype I] {c : Selection g}

theorem missing_sum (c : Selection g) : g-c.size =
    ∑ x, if (c x).isSome then 0 else 1 := by
  have t := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => (c i).isSome)
  rw [Finset.card_univ,Fintype.card_fin] at t
  have e : g-c.size = (Finset.univ.filter fun x => ¬(c x).isSome).card := by
    unfold Selection.size
    omega
  rw [e,Finset.card_filter]
  simp only [ite_not]

theorem missing_batch (h : (batch B E V).Packing c) :
    g-c.size = ∑ i, (s i - (restrictPack E c i).size) := by
  simp only [missing_sum,restrict_some h]
  rw [← Equiv.sum_comp E (fun x => if (c x).isSome then (0:ℕ) else 1),
    Fintype.sum_sigma]
  rfl

theorem missing_merge {p : ∀ i, Selection (s i)} (h : ∀ i, (B i).Packing (p i))
    (E : (Σ i, Fin (s i)) ≃ Fin g) (V : (Σ i, Fin (t i)) ≃ Fin n) :
    g-(mergePack E p).size = ∑ i, (s i - (p i).size) := by
  rw [missing_batch (B := B) (V := V) (merge_packing h)]
  simp only [restrict_merge]

end FccHP.Tripartite
