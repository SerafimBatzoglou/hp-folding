module

public import CubicHP.RatioReduction

/-! Designated bits and a separate finite alphabet for the auxiliary
    variables. Use a one-hot representation with a total decoder. -/
@[expose] public section
namespace CubicHP.Alphabet
open Clause Constraint

/-- Inputs are single bits. Auxiliary symbols are in an alphabet of
    size s+1. The two sorts have distinct addresses. -/
abbrev Address (t m : ℕ) := Fin t ⊕ Fin m
abbrev Symbol (s : ℕ) := Bit ⊕ Fin (s+1)

structure Queries (l t m k s : ℕ) where
  address : Fin l → Fin k → Address t m
  accepts : Fin l → (Fin k → Symbol s) → Bool

variable {l t m k s : ℕ}

def readCell (x : Assignment t) (z : Fin m → Fin (s+1)) : Address t m → Symbol s :=
  Sum.map x z

def atRow (T : Queries l t m k s) (x : Assignment t) (z : Fin m → Fin (s+1)) (j : Fin l) :=
  T.accepts j (readCell x z ∘ T.address j)

def failed (T : Queries l t m k s) (x : Assignment t) (z : Fin m → Fin (s+1)) :=
  Finset.univ.filter (fun j => atRow T x z j ≠ true)

structure TestsFor (T : Queries l t m k s) (accept : Assignment t → Prop) (R : ℕ) : Prop where
  positive : 0 < l
  complete : ∀ x, accept x → ∃ z, ∀ j, atRow T x z j = true
  sound : (∃ x, accept x) → ∀ x z, ∃ x', accept x' ∧
    l*distance x x' ≤ R*(failed T x z).card*t

def writeSymbol (i : Fin (s+1)) : Assignment (s+1) := fun j => if i = j then 1 else 0

def symbol (b : Assignment (s+1)) : Fin (s+1) :=
  ((List.finRange (s+1)).find? fun i => decide (b i = 1)).getD 0

theorem symbol_write (i : Fin (s+1)) : symbol (writeSymbol i) = i := by
  unfold symbol
  cases e : (List.finRange (s+1)).find? (fun j => decide (writeSymbol i j = 1)) with
  | none =>
    have := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp [writeSymbol] at this
  | some j =>
    have : writeSymbol i j = 1 := by simpa using List.find?_some e
    by_cases h : i = j
    · exact h.symm
    · simp [writeSymbol,h] at this

abbrev width (k s : ℕ) := k*(s+1)
abbrev size (t m s : ℕ) := t + m*(s+1)

def wire : (Fin t ⊕ (Fin m × Fin (s+1))) ≃ Fin (size t m s) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def designated (m s : ℕ) (i : Fin t) : Fin (size t m s) :=
  wire (m := m) (s := s) (.inl i)

def pack (x : Assignment t) (z : Fin m → Fin (s+1)) : Assignment (size t m s) :=
  (Sum.elim x (fun p => writeSymbol (z p.1) p.2)) ∘ wire.symm

def aux (b : Assignment (size t m s)) (i : Fin m) : Fin (s+1) :=
  symbol fun j => b (wire (t := t) (.inr (i,j)))

theorem pack_inputs (x : Assignment t) (z : Fin m → Fin (s+1)) :
    pack x z ∘ designated m s = x := by
  funext i
  simp [pack,designated]

theorem pack_aux (x : Assignment t) (z : Fin m → Fin (s+1)) :
    aux (t := t) (m := m) (s := s) (pack x z) = z := by
  funext i
  simp [pack,aux,symbol_write]

end CubicHP.Alphabet
