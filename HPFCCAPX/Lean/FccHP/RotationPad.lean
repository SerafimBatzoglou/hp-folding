module

public import FccHP.RotationMachine

/-! On a padded slot, undo the product labeling. A slot in the surplus block returns to itself. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def pack (n D : ℕ) (p : Pair) : Pair := (p.1%n,p.2 + D*(p.1/n))

def unpack (n D : ℕ) (p : Pair) : Pair := (p.1 + n*(p.2/D),p.2%D)

theorem undo (n : ℕ) (i : ℕ) (d : Fin D) :
    unpack n D (pack n D (i,d.val)) = (i,d.val) := by
  have h : 0 < D := Nat.zero_lt_of_lt d.isLt
  simp only [pack,unpack,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt d.isLt,Nat.zero_add,
    Nat.mod_add_div,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d.isLt]

def pad (D n m : ℕ) (L : ℕ → ℕ → Pair) (p : Pair) :=
  let r := unpack n D p
  if r.1 < m then pack n D (L r.1 r.2) else p

variable {c : ℕ}

theorem pad_eq (h : m ≤ c*n) (G : Map m D)
    (L : ℕ → ℕ → Pair) (ok : ∀ p : Fin m × Fin D, L p.1.val p.2.val = nat (G p))
    (p : Fin n × Fin (c*D)) :
    pad D n m L (nat p) = nat (Expander.pad h G p) := by
  obtain ⟨e,rfl⟩ := (Expander.relabel h D).surjective p
  rw [Expander.pad,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases e with
  | inl e =>
    change pad D n m L (pack n D (e.1.val,e.2.val)) = pack n D (nat (G e))
    simp only [pad,undo n _ e.2,ite_eq_left e.1.isLt,ok e]
  | inr e =>
    change pad D n m L (pack n D (m+e.1.val,e.2.val)) = pack n D (m+e.1.val,e.2.val)
    simp only [pad,undo n _ e.2,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]

end FccHP.Rotation
