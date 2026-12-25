module

public import CubicHP.Collision

/-! Transfer a bound on distinct symbol-port pairs to repeated parent
    occurrences using the multiplicity of each symbol. -/
@[expose] public section
namespace CubicHP.Code
variable {P α β : Type} [DecidableEq α] [DecidableEq β] {q D bound Δ : ℕ}

def Limited {τ : Type} [DecidableEq τ] (s : Finset P) (f : P → τ) (k : ℕ) :=
  ∀ y, (s.filter fun p => f p = y).card ≤ k

def key (u : P → α) (x : P × Fin q) : α × Fin q := (u x.1,x.2)

theorem Limited.keys {s : Finset P} {u : P → α} (lim : Limited s u Δ) :
    Limited (s ×ˢ (Finset.univ : Finset (Fin q))) (key u) Δ := by
  intro y
  refine (Finset.card_le_card_of_injOn Prod.fst (t := s.filter fun p => u p = y.1) ?_ ?_).trans
    (lim y.1)
  · intro x hx
    obtain ⟨a,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp a).1,congrArg Prod.fst e⟩
  · intro x hx z hz eq
    have same := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm
    exact Prod.ext eq (congrArg (fun t : α × Fin q => t.2) same)

theorem Limited.subset {s t : Finset P} {u : P → α} (lim : Limited s u Δ) (sub : t ⊆ s) :
    Limited t u Δ :=
  fun y => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (lim y)

theorem Expands.lift {γ : α × Fin q → β} (h : Expands γ bound D)
    {s : Finset P} {u : P → α} (small : s.card ≤ bound) (lim : Limited s u Δ)
    {bad : Finset (P × Fin q)} (sub : bad ⊆ s ×ˢ Finset.univ)
    (dup : ∀ x ∈ bad, key u x ∈ duplicates (s.image u ×ˢ Finset.univ) γ) :
    D * bad.card ≤ 2*Δ*s.card*q := by
  have l : Limited bad (key u) Δ := lim.keys.subset sub
  have one := Finset.card_le_mul_card_image_of_maps_to dup Δ (fun y _ => l y)
  have two := h.duplicates_le (s := s.image u) (Finset.card_image_le.trans small)
  refine (Nat.mul_le_mul_left D one).trans ?_
  rw [Nat.mul_left_comm D Δ]
  refine (Nat.mul_le_mul_left Δ two).trans ?_
  have le := Nat.mul_le_mul_left Δ (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right q (Finset.card_image_le (f := u) (s := s))))
  exact le.trans (le_of_eq (by ac_rfl))

end CubicHP.Code
