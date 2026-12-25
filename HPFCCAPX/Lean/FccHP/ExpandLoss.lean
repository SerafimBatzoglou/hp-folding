module

public import FccHP.FiberLoss

/-! Expansion is needed on sets of distinct symbols of bounded
size. Here n is the denominator in the allowed relative loss 1/n. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}
variable [DecidableEq β] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {D : ℕ} {sym : α → β} {gen : β × δ → γ} {Y : Finset (α × δ)}

def ports (A : Finset α) (δ : Type) [Fintype δ] := A ×ˢ (Finset.univ : Finset δ)

def Expands (gen : β × δ → γ) (K n : ℕ) :=
  ∀ A : Finset β, A.card ≤ K →
    (ports A δ).card*n ≤ ((ports A δ).image gen).card*n + (ports A δ).card

omit [DecidableEq β] [DecidableEq δ] in
theorem Expands.of_loss {loss : ℕ}
    (bound : ∀ A : Finset β, A.card ≤ K →
      A.card * (Fintype.card δ - loss) ≤ ((ports A δ).image gen).card)
    (small : loss*n ≤ Fintype.card δ) : Expands gen K n := by
  intro A size
  have h := bound A size
  rw [Nat.mul_sub] at h
  have le : A.card * Fintype.card δ ≤ ((ports A δ).image gen).card + A.card*loss := by omega
  have cost := Nat.mul_le_mul_right n le
  rw [Nat.add_mul,Nat.mul_assoc A.card loss] at cost
  simp only [ports,Finset.card_product,Finset.card_univ]
  exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)

omit [DecidableEq β] [DecidableEq δ] in
theorem Expands.repeated (expands : Expands gen K n) {A : Finset β} (size : A.card ≤ K)
    {bad : Finset (β × δ)} (sub : bad ⊆ ports A δ)
    (twice : ∀ x ∈ bad, ∃ y ∈ ports A δ, x ≠ y ∧ gen x = gen y) :
    bad.card*n ≤ 2*(A.card*Fintype.card δ) := by
  have count := Nat.mul_le_mul_right n (repeat_cost gen sub twice)
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 2] at count
  have le := expands A size
  rw [← show (ports A δ).card = A.card*Fintype.card δ by simp [ports]]
  omega

def key (sym : α → β) (x : α × δ) : β × δ := (sym x.1,x.2)

theorem key_sub (sub : Y ⊆ ports X δ) :
    Y.image (key sym) ⊆ ports (X.image sym) δ := by
  intro z hz
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp (sub m)).1,Finset.mem_univ _⟩

theorem key_bound (sub : Y ⊆ ports X δ)
    (mult : ∀ b, (X.filter (fun i => sym i = b)).card ≤ D) :
    Y.card ≤ (Y.image (key sym)).card * D := by
  apply fibers (key sym) (fun _ h => Finset.mem_image_of_mem _ h)
  intro b _
  apply le_trans _ (mult b.1)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x m
    obtain ⟨u,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (sub u)).1,congrArg Prod.fst e⟩
  · intro x m y l eq
    exact Prod.ext eq (congrArg (@Prod.snd β δ)
      ((Finset.mem_filter.mp m).2.trans (Finset.mem_filter.mp l).2.symm))

end FccHP.Coding
