module

public import FccHP.PVExpansion

/-! Store the port value followed by k field values, each in
little-endian binary, with deterministic zero padding. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}
variable {u : ℕ} {P : K[X]}

variable {b w : ℕ}

def binary (x : Fin (2^b)) : Seven.Bits b := fun i => x.val.testBit i.val

theorem binary_inj : Function.Injective (binary (b := b)) := by
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < b
  · exact congrFun eq ⟨i,h⟩
  have up := two_mono (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le up),Nat.testBit_lt_two_pow (y.isLt.trans_le up)]

def fieldBits {F : Type} (number : Fin (2^b) ≃ F)
    (x : F × (Fin k → F)) (j : Fin w) : Bool :=
  if h : j.val < (k+1)*b then
    let y : Fin (k+1) × Fin b := finProdFinEquiv.symm ⟨j.val,h⟩
    let u := Fin.cases x.1 x.2 y.1
    binary (number.symm u) y.2
  else false

theorem unpack {F : Type} (number : Fin (2^b) ≃ F)
    (x : F × (Fin k → F)) (fit : (k+1)*b ≤ w) (j : Fin (k+1)) (i : Fin b) :
    fieldBits number x (Fin.castLE fit (finProdFinEquiv (j,i))) =
      binary (number.symm (Fin.cases x.1 x.2 j)) i := by
  let y := finProdFinEquiv (j,i)
  unfold fieldBits
  rw [dite_eq_left (show (Fin.castLE fit y).val < (k+1)*b from y.isLt)]
  change binary (number.symm (Fin.cases x.1 x.2 (finProdFinEquiv.symm y).1))
    (finProdFinEquiv.symm y).2 = _
  simp [y]

theorem fieldBits_inj {F : Type} (number : Fin (2^b) ≃ F) (fit : (k+1)*b ≤ w) :
    Function.Injective (fieldBits (k := k) (w := w) number) := by
  intro x y eq
  have same (j : Fin (k+1)) : Fin.cases (motive := fun _ => F) x.1 x.2 j =
      Fin.cases (motive := fun _ => F) y.1 y.2 j := by
    apply number.symm.injective
    apply binary_inj
    funext i
    rw [← unpack _ x fit j i,← unpack _ y fit j i,eq]
  exact Prod.ext (same 0) (funext fun j => same j.succ)

end FccHP.Coding
