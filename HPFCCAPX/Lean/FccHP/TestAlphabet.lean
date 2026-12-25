module

public import FccHP.TestSymbols

/-! Explicit codecs for positive finite alphabets of varying sizes.
Unused words decode to the first symbol. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

namespace Symbols

def num (d : ℕ) : Pattern d ≃ Fin (2^d) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def letters (q : Fin v → ℕ) (d : ℕ) (pos : ∀ x, 0 < q x) (ok : ∀ x, q x ≤ 2^d) :
    Codec (fun x => Fin (q x)) d where
  read x u := if h : (num d u).val < q x then ⟨(num d u).val,h⟩ else ⟨0,pos x⟩
  put x t := (num d).symm (Fin.castLE (ok x) t)
  law x u := by simp [u.isLt]

def booleans (v d : ℕ) (h : 0 < d) : Codec (fun _ : Fin v => Bool) d where
  read _ u := u ⟨0,h⟩
  put _ a := fun _ => a
  law _ _ := rfl

end Symbols

end FccHP.Test
