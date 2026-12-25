module

public import FccHP.ClashCount

/-! One deterministic pruning step. Each retained child remembers
the original name and the entire address, with its new port appended. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}
variable [DecidableEq β] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {D : ℕ} {sym : α → β} {gen : β × δ → γ} {Y : Finset (α × δ)}
variable [DecidableEq α] {ι : Type} {label : α → ι} {child : α × δ → Site}

def retain (X : Finset α) (loc : α → Site) (sym : α → β) (gen : β × δ → γ)
    (S : ℕ) := ports X δ \ clashes X loc sym gen S

theorem retain_sub : retain X loc sym gen S ⊆ ports X δ := Finset.sdiff_subset

theorem retain_count :
    (retain X loc sym gen S).card + (clashes X loc sym gen S).card = X.card*Fintype.card δ := by
  have sub : clashes X loc sym gen S ⊆ ports X δ := fun _ m => (mem_clashes.mp m).1
  rw [retain,Finset.card_sdiff_add_card_eq_card sub]
  simp [ports]

theorem descend (ok : DistinctNearby X loc sym label S)
    (parents : ∀ i ∈ ports X δ, ∀ j ∈ ports X δ, child j ∈ box (4*R) (child i) →
      loc j.1 ∈ box S (loc i.1)) :
    DistinctNearby (retain X loc sym gen S) child (gen ∘ key sym) (key label) R := by
  intro i a j b near eq
  obtain ⟨hi,unmarked⟩ := Finset.mem_sdiff.mp a
  have hj := retain_sub b
  have close := parents i hi j hj near
  have same : key sym i = key sym j := by
    by_contra ne
    exact unmarked (mem_clashes.mpr ⟨hi,j,hj,close,ne,eq⟩)
  obtain ⟨symbol,port⟩ := Prod.mk.inj same
  have parent := ok i.1 (Finset.mem_product.mp hi).1 j.1 (Finset.mem_product.mp hj).1
    (box_mono close (by omega)) symbol
  exact Prod.ext parent port

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem parent_bound {L : ℕ} (reach : ∀ i ∈ ports X δ, child i ∈ box L (loc i.1))
    (scale : 4*R+2*L ≤ S) (i : α × δ) (a : i ∈ ports X δ) (j : α × δ) (b : j ∈ ports X δ)
    (near : child j ∈ box (4*R) (child i)) : loc j.1 ∈ box S (loc i.1) :=
  box_mono (box_add (box_add (reach i a) near) (box_symm (reach j b))) (by omega)

end FccHP.Coding
