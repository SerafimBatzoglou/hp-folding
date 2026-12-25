module

public import CubicHP.Budget

/-! Transport through an injective numbering of children into a
    target list of the same size. Only equality of tags is needed. -/
@[expose] public section
namespace CubicHP.Code

theorem Certified.rename {P Q α τ σ : Type} [DecidableEq Q] {S D Δ : ℕ}
    {s : Finset P} {t : Finset Q} {z : Q → Site} {u : P → α} {v : Q → α}
    {a : P → τ} {b : Q → σ} (k : P → Q) (inj : Function.Injective k)
    (sub : ∀ x ∈ s, k x ∈ t) (size : t.card = s.card)
    (symbol : ∀ x, v (k x) = u x) (tag : ∀ x y, a x = a y → b (k x) = b (k y))
    (cert : Certified s (z ∘ k) S u a D Δ) :
    Certified t z S v b D Δ := by
  obtain ⟨good,h,sep,loss⟩ := cert
  refine ⟨good.image k,Finset.image_subset_iff.mpr (fun x hx => sub x (h hx)),?_,?_⟩
  · intro p hp r hr close eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    rw [symbol,symbol] at eq
    exact tag x y (sep x hx y hy close eq)
  · rwa [size,Finset.card_image_of_injective _ inj]

end CubicHP.Code
