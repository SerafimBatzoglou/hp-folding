module

public import FccHP.ExpandLoss

/-! Apply expansion once per window and lift from distinct
symbol-port pairs to parent occurrences with multiplicity D. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}
variable [DecidableEq β] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {D : ℕ} {sym : α → β} {gen : β × δ → γ} {Y : Finset (α × δ)}

theorem local_loss (expands : Expands gen K n)
    (size : X.card ≤ K) (mult : ∀ b, (X.filter (fun i => sym i = b)).card ≤ D)
    (sub : Y ⊆ ports X δ)
    (twice : ∀ i ∈ Y, ∃ j ∈ ports X δ,
        key sym i ≠ key sym j ∧ gen (key sym i) = gen (key sym j)) :
    Y.card*n ≤ X.card*(Fintype.card δ*2*D) := by
  have bound : (Y.image (key sym)).card*n ≤ 2*((X.image sym).card*Fintype.card δ) := by
    refine expands.repeated (Finset.card_image_le.trans size) (key_sub sub) ?_
    intro b mem
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨j,k,ne,eq⟩ := twice _ m
    exact ⟨key sym j,key_sub (X := X) (sym := sym) (Y := ports X δ) (by exact Finset.Subset.refl _)
      (Finset.mem_image_of_mem _ k),ne,eq⟩
  calc
    _ ≤ ((Y.image (key sym)).card*D)*n := Nat.mul_le_mul_right _ (key_bound sub mult)
    _ = ((Y.image (key sym)).card*n)*D := by ac_rfl
    _ ≤ 2*(X.card*Fintype.card δ)*D := Nat.mul_le_mul_right _ (bound.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Finset.card_image_le)))
    _ = _ := by ac_rfl

def Clash (X : Finset α) (loc : α → Site) (sym : α → β) (gen : β × δ → γ)
    (S : ℕ) (i : α × δ) :=
  ∃ j ∈ ports X δ, loc j.1 ∈ box S (loc i.1) ∧ key sym i ≠ key sym j ∧
    gen (key sym i) = gen (key sym j)

instance (i : α × δ) : Decidable (Clash X loc sym gen S i) := by
  unfold Clash
  infer_instance

def clashes (X : Finset α) (loc : α → Site) (sym : α → β) (gen : β × δ → γ)
    (S : ℕ) : Finset (α × δ) :=
  (ports X δ).filter (Clash X loc sym gen S)

theorem mem_clashes {i : α × δ} : i ∈ clashes X loc sym gen S ↔
    i ∈ ports X δ ∧ Clash X loc sym gen S i := Finset.mem_filter

end FccHP.Coding
