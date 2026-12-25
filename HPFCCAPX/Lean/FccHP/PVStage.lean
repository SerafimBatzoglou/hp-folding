module

public import FccHP.FieldBits

/-! Instantiation at the exact packet sizes. Specifying a field,
its numbering and a monic irreducible polynomial suffices. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

structure Stage (r i : ℕ) where
  K : Type
  [field : Field K]
  number : Fin (arity r i) ≃ K
  modulus : Polynomial K
  monic : modulus.Monic
  irr : Irreducible modulus
  degree : modulus.natDegree = width r (i+1)

attribute [instance] Stage.field

noncomputable def Stage.rule (a : Stage r i) : Rule r i :=
  fieldBits (k := 20*rate r i) (b := 2*rate r i) a.number ∘
    tuple a.modulus (20*rate r i) a.number

theorem Stage.expands (a : Stage r i) (big : Large r) :
    Expands a.rule (2^(20*rate r i)) (2^rate r i) := by
  let _ : Fintype a.K := Fintype.ofEquiv _ a.number
  have l := big.at_level i
  have pos : 0 < width r (i+1) := by
    rw [width_succ]
    exact Nat.pow_pos (by have := l.lower; omega)
  unfold rule
  apply pv_expands a.monic a.irr a.degree pos
  · apply fieldBits_inj
    rw [Nat.mul_comm]
    exact l.fit
  · rw [width_succ]
    exact l.code_loss

abbrev Stages (r : ℕ) := (i : ℕ) → Stage r i

noncomputable def rules (tower : Stages r) : Rules r := fun i => (tower i).rule

theorem rules_expand (tower : Stages r) (big : Large r) (h : ℕ) :
    Expansive (rules tower) h :=
  fun i _ => (tower i).expands big

end FccHP.Coding
