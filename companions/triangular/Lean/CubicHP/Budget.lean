module

public import CubicHP.Separation

/-! Inherited deletions and new collisions. At each descent the
    reciprocal loss parameter drops by at least a factor of two. -/
@[expose] public section
namespace CubicHP.Code

def Certified {P α τ : Type} (s : Finset P) (z : P → Site) (S : ℕ) (u : P → α)
    (tag : P → τ) (D Δ : ℕ) :=
  ∃ good ⊆ s, Separated good z S u tag ∧ D*(s.card-good.card) ≤ 32*Δ*s.card

theorem carry_loss {D E Δ n a q b c : ℕ} (gap : 2*D ≤ E)
    (prev : E * (n-a) ≤ 32*Δ*n) (sub : a ≤ n)
    (fresh : D*b ≤ 16*Δ*a*q) (split : c+b = a*q) :
    D*(n*q-c) ≤ 32*Δ*(n*q) := by
  have old := Nat.mul_le_mul_right q ((Nat.mul_le_mul_right (n-a) gap).trans prev)
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2,show 32 = 2*16 by rfl,
    Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.mul_assoc 2] at old
  have small := fresh.trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (16*Δ) sub))
  rw [Nat.mul_assoc D,Nat.sub_mul] at old
  have := Nat.mul_le_mul_right q sub
  rw [show n*q-c = n*q-a*q+b by omega,Nat.mul_add,
    show 32 = 2*16 by rfl,Nat.mul_assoc 2,Nat.mul_assoc 2,← Nat.mul_assoc (16*Δ)]
  omega

variable {P α β τ : Type} [DecidableEq P] [DecidableEq α] [DecidableEq β] [DecidableEq τ]
  {s : Finset P} {z : P → Site} {u : P → α} {tag : P → τ}
  {S T R D E Δ q bound : ℕ} {γ : α × Fin q → β} {ref : P × Fin q → Site}

theorem Certified.step (prev : Certified s z S u tag E Δ)
    (density : Limited s z 2) (degree : Limited s tag Δ)
    (expand : Expands γ bound D) (size : 2*(2*(2*S)+1)^3 ≤ bound)
    (near : ∀ x ∈ s ×ˢ Finset.univ, ref x ∈ box R (z x.1))
    (gap : 4*T+R+R ≤ S) (rate : 2*D ≤ E) :
    Certified (s ×ˢ Finset.univ) ref T (γ ∘ key u) (key tag) D Δ := by
  obtain ⟨good,sub,sep,loss⟩ := prev
  have sc : good ×ˢ (Finset.univ : Finset (Fin q)) ⊆ s ×ˢ Finset.univ :=
    Finset.product_subset_product sub (Finset.Subset.refl _)
  have bound' := flagged_bound expand (density.subset sub) size (sep.limited (degree.subset sub))
  have mem : flagged good z S u γ ⊆ good ×ˢ Finset.univ := Finset.filter_subset ..
  have split := Finset.card_sdiff_add_card_eq_card mem
  rw [Finset.card_product,Finset.card_fin] at split
  refine ⟨kept good z S u γ,Finset.Subset.trans Finset.sdiff_subset sc,
    sep.step (fun x hx => near x (sc hx)) gap,?_⟩
  rw [Finset.card_product,Finset.card_fin]
  exact carry_loss rate loss (Finset.card_le_card sub) bound' split

end CubicHP.Code
