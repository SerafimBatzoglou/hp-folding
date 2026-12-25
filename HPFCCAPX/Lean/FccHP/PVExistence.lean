module

public import FccHP.PVStage
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement

/-! Existence on arbitrary scales. The proof uses a primitive element
and finite enumeration. A polynomial-time implementation needs its
own arithmetic construction. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

theorem stage_exists (big : Large r) (i : ℕ) : Nonempty (Stage r i) := by
  have positive := (big.at_level i).lower
  have nonzero : width r (i+1) ≠ 0 := by
    rw [width_succ]
    exact pow_ne_zero _ (by omega)
  let _ : NeZero (width r (i+1)) := ⟨nonzero⟩
  let K := GaloisField 2 (2*rate r i)
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K = arity r i := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ (by omega)
  let E := FiniteField.Extension K 2 (width r (i+1))
  obtain ⟨x,gen⟩ := Field.exists_primitive_element K E
  have alg := IsIntegral.of_finite K x
  refine ⟨⟨K,(Fintype.equivFinOfCardEq size).symm,minpoly K x,minpoly.monic alg,
    minpoly.irreducible alg,?_⟩⟩
  rw [← IntermediateField.adjoin.finrank alg,gen]
  exact (IntermediateField.topEquiv (F := K) (E := E)).toLinearEquiv.finrank_eq.trans
    (FiniteField.finrank_extension K 2 (width r (i+1)))

theorem stages_exist (big : Large r) : Nonempty (Stages r) :=
  ⟨fun i => Classical.choice (stage_exists big i)⟩

end FccHP.Coding
