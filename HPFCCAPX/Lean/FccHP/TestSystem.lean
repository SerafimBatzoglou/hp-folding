module

public import FccHP.ClauseBest
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-! Fixed-width Boolean constraints with arbitrary truth tables and
possibly repeated variables. Arity zero is permitted. -/
@[expose] public section
namespace FccHP.Test

abbrev Pattern (w : ℕ) := Fin w → Bool

structure System (v m w : ℕ) where
  name : Fin m → Fin w → Fin v
  accepts : Fin m → Pattern w → Bool

variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Fin v → Bool}

def input (T : System v m w) (a : Fin v → Bool) (i : Fin m) : Pattern w :=
  fun j => a (T.name i j)

def Pass (T : System v m w) (a : Fin v → Bool) (i : Fin m) :=
  T.accepts i (input T a i) = true

def Satisfiable (T : System v m w) := ∃ a, ∀ i, Pass T a i

def failures (T : System v m w) (a : Fin v → Bool) :=
  Finset.univ.filter (fun i => T.accepts i (input T a i) ≠ true)

abbrev TestId (m w : ℕ) := Fin m × Pattern w
abbrev Aux (m w : ℕ) := TestId m w × Fin (w+1)
abbrev Step (w : ℕ) := Bool ⊕ Fin w
abbrev Row (m w : ℕ) := TestId m w × Step w

def factor (w : ℕ) := 2^w*(w+2)
def length (m w : ℕ) := factor w*m
def vars (v m w : ℕ) := v + m*2^w*(w+1)

def index (m w : ℕ) : TestId m w ≃ Fin (m*2^w) :=
  let p := ((Equiv.refl (Fin w)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv
  ((Equiv.refl _).prodCongr p).trans finProdFinEquiv

def row (m w : ℕ) : Row m w ≃ Fin (length m w) :=
  let s := (finTwoEquiv.symm.sumCongr (Equiv.refl (Fin w))).trans finSumFinEquiv
  (((index m w).prodCongr s).trans finProdFinEquiv).trans (finCongr (by unfold length factor; ring))

def label (v m w : ℕ) : Fin v ⊕ Aux m w ≃ Fin (vars v m w) :=
  let u := ((index m w).prodCongr (Equiv.refl (Fin (w+1)))).trans finProdFinEquiv
  ((Equiv.refl _).sumCongr u).trans finSumFinEquiv

end FccHP.Test
