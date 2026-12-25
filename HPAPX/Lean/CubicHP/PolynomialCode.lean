module

public import CubicHP.Residues

/-! Image theorem for the binary-exponent polynomial code. All
    inputs and all ports are explicit, with arbitrary finite field,
    injective port numbering and monic irreducible modulus. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial
variable {F : Type} [Field F] [DecidableEq F] {u q k : ℕ}

noncomputable def polySymbol (k : ℕ) (P : F[X]) (π : Fin q → F)
    (x : (Fin u → Bool) × Fin q) : F × (Fin k → F) :=
  (π x.2,fun j => (squareRep P (bitPoly F x.1) j.val).eval (π x.2))

noncomputable def polynomialTable {P : F[X]} [Fact (Irreducible P)] (k : ℕ)
    (m : P.Monic) (size : P.natDegree = u) (pos : 0 < u) :
    PowerTable F (AdjoinRoot P) (Fin u → Bool) k (u-1) where
  φ := AdjoinRoot.mk P
  value v := AdjoinRoot.mk P (bitPoly F v)
  distinct := bitPoly_distinct m size pos
  poly x j := squareRep P (bitPoly F x) j.val
  small _ j := Nat.le_sub_one_of_lt (squareRep_small m size _ (ofFn_natDegree_lt pos _) j.val)
  power x j := squareRep_power m (bitPoly F x) j.val

theorem polynomial_image [Fintype F] {P : F[X]} (m : P.Monic) (irr : Irreducible P)
    (size : P.natDegree = u) (pos : 0 < u) {π : Fin q → F} (inj : Function.Injective π)
    (s : Finset (Fin u → Bool)) (small : s.card ≤ 2^k) :
    s.card * (q-k*(u-1)) ≤ ((s ×ˢ Finset.univ).image (polySymbol k P π)).card := by
  let : Fact (Irreducible P) := ⟨irr⟩
  exact (polynomialTable k m size pos).image_bound s small inj

theorem padded_image [Fintype F] {P : F[X]} (m : P.Monic) (irr : Irreducible P)
    (size : P.natDegree = u) (pos : 0 < u) {π : Fin q → F} (inj : Function.Injective π)
    {B : Type} [DecidableEq B] {pad : F × (Fin k → F) → B} (pad_inj : Function.Injective pad)
    (s : Finset (Fin u → Bool)) (small : s.card ≤ 2^k) :
    s.card * (q-k*(u-1)) ≤ ((s ×ˢ Finset.univ).image (pad ∘ polySymbol k P π)).card := by
  rw [← Finset.image_image,Finset.card_image_of_injective _ pad_inj]
  exact polynomial_image m irr size pos inj s small

end CubicHP.Code
