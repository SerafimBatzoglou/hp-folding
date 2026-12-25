module

public import CubicHP.PolynomialCode
public import Mathlib.FieldTheory.Finite.Extension

/-! Mathematical existence of all symbol maps using finite extensions.
    Choices of a field presentation, generator and binary encoding
    are not a runtime algorithm. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial

theorem modulus_exists (F : Type) [Field F] [Finite F] [CharP F 2]
    {u : ℕ} (pos : 0 < u) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P.natDegree = u := by
  have : NeZero u := NeZero.of_pos pos
  let b := Field.powerBasisOfFiniteOfSeparable F (FiniteField.Extension F 2 u)
  exact ⟨minpoly F b.gen,minpoly.monic b.isIntegral_gen,minpoly.irreducible b.isIntegral_gen,
    b.natDegree_minpoly.trans (b.finrank.symm.trans (FiniteField.finrank_extension F 2 u))⟩

theorem padding_exists (F : Type) [Fintype F] {t k v : ℕ} (size : Fintype.card F = 2^t)
    (width : t*(k+1) ≤ v) :
    Nonempty ((F × (Fin k → F)) ↪ (Fin v → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_bool,size,← Nat.pow_succ',← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) width

theorem map_exists {u t k v : ℕ} (positive : 0 < u) (base : 0 < t) (width : t*(k+1) ≤ v) :
    ∃ γ : (Fin u → Bool) × Fin (2^t) → (Fin v → Bool),
      ∀ s : Finset (Fin u → Bool), s.card ≤ 2^k →
        s.card * (2^t-k*(u-1)) ≤ ((s ×ˢ Finset.univ).image γ).card := by
  classical
  let F := GaloisField 2 t
  let : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F = 2^t :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 t base.ne')
  let π : Fin (2^t) ≃ F := Fintype.equivOfCardEq ((Fintype.card_fin _).trans size.symm)
  obtain ⟨P,m,irr,deg⟩ := modulus_exists F positive
  obtain ⟨enc⟩ := padding_exists F size width
  exact ⟨enc ∘ polySymbol k P π,padded_image m irr deg positive π.injective enc.injective⟩

end CubicHP.Code
