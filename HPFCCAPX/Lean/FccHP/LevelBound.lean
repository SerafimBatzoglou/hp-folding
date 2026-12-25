module

public import FccHP.Descend

/-! A complete single-level bound. The two-site condition is
expressed using a distinguishing bit on endpoint occurrences. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}
variable [DecidableEq β] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {D : ℕ} {sym : α → β} {gen : β × δ → γ} {Y : Finset (α × δ)}
variable [DecidableEq α] {ι : Type} {label : α → ι} {child : α × δ → Site}

omit [DecidableEq α] in
theorem window_bound {bit : α → Bool}
    (record : Function.Injective (fun i => (loc i,bit i))) (X : Finset α) (c : Site) :
    (window X loc (2*S) c).card ≤ 2*(4*S+1)^3 := by
  let B := box (2*S) c
  have sub : Set.MapsTo (fun i => (loc i,bit i)) (↑(window X loc (2*S) c))
      (↑(B ×ˢ (Finset.univ : Finset Bool))) :=
    fun _ m => Finset.mem_product.mpr ⟨(mem_window.mp m).2,Finset.mem_univ _⟩
  have h := Finset.card_le_card_of_injOn _ sub record.injOn
  rw [Nat.mul_comm 2 ((4*S+1)^3)]
  simpa only [B,Finset.card_product,Finset.card_univ,Fintype.card_bool,box_card,
    show 2*(2*S) = 4*S by omega] using h

theorem level_bound [DecidableEq ι] {bit : α → Bool} {L : ℕ}
    (ok : DistinctNearby X loc sym label S)
    (record : Function.Injective (fun i => (loc i,bit i)))
    (copies : ∀ a, (X.filter (fun i => label i = a)).card ≤ D)
    (expands : Expands gen K n) (capacity : 2*(4*S+1)^3 ≤ K)
    (reach : ∀ i ∈ ports X δ, child i ∈ box L (loc i.1))
    (scale : 4*R+2*L ≤ S) :
    let Y := retain X loc sym gen S
    Y ⊆ ports X δ ∧
    DistinctNearby Y child (gen ∘ key sym) (key label) R ∧
    (X.card*Fintype.card δ-Y.card)*n ≤ X.card*Fintype.card δ*(16*D) := by
  refine ⟨retain_sub,descend ok (parent_bound reach scale),?_⟩
  rw [← retain_count (loc := loc) (S := S) (sym := sym) (gen := gen),Nat.add_sub_cancel_left,
    retain_count]
  exact clash_count expands (fun c => (window_bound record X c).trans capacity)
    (ok.multiplicity copies)

end FccHP.Coding
