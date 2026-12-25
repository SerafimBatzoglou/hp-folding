module

public import FccHP.TowerStep

/-! Executable ground fields of every required binary dimension, with inverse numbering. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

structure Level (n : ℕ) where
  F : Type
  [ops : Field F]
  number : Fin (2^(2^n)) ≃ F
  mark : F
  valid : Seed mark

attribute [instance] Level.ops

def base : Level 0 where
  F := ZMod 2
  number := (ZMod.finEquiv 2).toEquiv
  mark := 1
  valid := by
    have h : Avoid (1 : ZMod 2) := by unfold Avoid; decide
    exact ⟨by decide,h,by rw [inv_one]; exact h⟩

theorem card_step (n : ℕ) : 2^(2^(n+1)) = 2^(2^n) * 2^(2^n) := by
  rw [pow_succ,mul_two,pow_add]

def Level.next {n : ℕ} (L : Level n) : Level (n+1) :=
  letI : Fact (∀ r, r^2 ≠ 1+L.mark*r) := L.valid.irred
  { F := Next L.mark
    number := (finCongr (card_step n)).trans (finProdFinEquiv.symm.trans
      ((L.number.prodCongr L.number).trans (equivProd _ _).symm))
    mark := generator L.mark
    valid := L.valid.step }

def ground : (n : ℕ) → Level n
  | 0 => base
  | n+1 => (ground n).next
end FccHP.Tower
