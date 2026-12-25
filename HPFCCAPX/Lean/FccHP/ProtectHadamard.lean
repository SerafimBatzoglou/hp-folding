module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Binary inner code indexed by all masks of length b. Translation by
a differing coordinate exchanges agreement and disagreement. -/
@[expose] public section
namespace FccHP.Protect
variable {b t : ℕ}

abbrev Vector (b : ℕ) := Fin b → ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Symbol (b : ℕ) := Fin (2^b)

def digit : ZMod 2 ≃ Bool := (ZMod.finEquiv 2).toEquiv.symm.trans finTwoEquiv

def pack (b : ℕ) : Vector b ≃ Symbol b :=
  ((Equiv.refl _).arrowCongr (ZMod.finEquiv 2).toEquiv.symm).trans finFunctionFinEquiv

def raw (x y : Vector b) : ZMod 2 := ∑ i, x i*y i

def inner (x : Symbol b) : Bits (2^b) := fun i =>
  digit (raw ((pack b).symm x) ((pack b).symm i))

def unitAt (j : Fin b) : Vector b := fun i => if i = j then 1 else 0

theorem raw_step (x y : Vector b) (j : Fin b) :
    raw x (y+unitAt j) = raw x y + x j := by
  simp [raw,unitAt,mul_add,Finset.sum_add_distrib]

theorem toggle : ∀ x y a c : ZMod 2, a ≠ c → (x + a = y + c ↔ x ≠ y) := by decide

def flip (j : Fin b) : Equiv.Perm (Symbol b) :=
  (pack b).permCongr (Equiv.addRight (unitAt j))

theorem exchange {x y : Symbol b} (j : Fin b)
    (h : (pack b).symm x j ≠ (pack b).symm y j) (i : Symbol b) :
    inner x (flip j i) = inner y (flip j i) ↔ inner x i ≠ inner y i := by
  have plus (z : Vector b) : Equiv.addRight (unitAt j) z = z + unitAt j := rfl
  simp only [inner,flip,Equiv.permCongr_apply,Equiv.symm_apply_apply,plus,
    raw_step,Equiv.apply_eq_iff_eq,ne_eq]
  exact toggle _ _ _ _ h

theorem distance {x y : Symbol b} (h : x ≠ y) :
    2*hammingDist (inner x) (inner y) = 2^b := by
  obtain ⟨j,t⟩ := Function.ne_iff.mp ((pack b).symm.injective.ne h)
  let f := fun i => inner x i ≠ inner y i
  have eq : (Finset.univ.filter f).card = (Finset.univ.filter (fun i => ¬f i)).card := by
    apply Finset.card_equiv (flip j)
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,ne_eq,not_not]
    exact (exchange j t i).symm
  have r := Finset.card_filter_add_card_filter_not (s := Finset.univ) f
  rw [← eq,Finset.card_univ,Fintype.card_fin] at r
  rw [two_mul]
  exact r

end FccHP.Protect
