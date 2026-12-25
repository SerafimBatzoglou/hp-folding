module

public import FccHP.WindowCharge

/-! Repeated image values cost at most twice the expansion loss.
An independent multiplicity bound transports this to occurrences. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}

variable [DecidableEq β]

theorem repeat_cost (f : α → β) {Y : Finset α} (sub : Y ⊆ X)
    (repeated : ∀ i ∈ Y, ∃ j ∈ X, i ≠ j ∧ f i = f j) :
    Y.card + 2*(X.image f).card ≤ 2*X.card := by
  have hits : Set.MapsTo f (↑Y) (↑(X.image f)) :=
    fun _ m => Finset.mem_image_of_mem _ (sub m)
  have one (b : β) (m : b ∈ X.image f) :
      (Y.filter (fun i => f i = b)).card + 2 ≤ 2*(X.filter (fun i => f i = b)).card := by
    let Q := Y.filter (fun i => f i = b)
    let P := X.filter (fun i => f i = b)
    have le : Q.card ≤ P.card := Finset.card_le_card (Finset.filter_subset_filter _ sub)
    by_cases h : Q.Nonempty
    · obtain ⟨i,g⟩ := h
      obtain ⟨inY,eq⟩ := Finset.mem_filter.mp g
      obtain ⟨j,inX,ne,same⟩ := repeated i inY
      have two : 1 < P.card := Finset.one_lt_card.mpr
        ⟨i,Finset.mem_filter.mpr ⟨sub inY,eq⟩,j,
          Finset.mem_filter.mpr ⟨inX,same.symm.trans eq⟩,ne⟩
      change Q.card + 2 ≤ 2*P.card
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp m
      have pos : 0 < P.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,eq⟩⟩
      have := Finset.not_nonempty_iff_eq_empty.mp h
      change Q.card + 2 ≤ 2*P.card
      rw [this,Finset.card_empty]
      omega
  have total := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum,
    ← Finset.card_eq_sum_card_fiberwise hits,← Finset.card_eq_sum_card_image f X,
    Nat.mul_comm _ 2] at total
  exact total

theorem fibers (f : α → β) {Y : Finset β} (hits : Set.MapsTo f (↑X) (↑Y))
    (small : ∀ b ∈ Y, (X.filter (fun i => f i = b)).card ≤ K) :
    X.card ≤ Y.card*K := by
  rw [Finset.card_eq_sum_card_fiberwise hits]
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum small

end FccHP.Coding
