module

public import FccHP.TestFamily

/-! Allow different alphabets for protected bits and auxiliary symbols.
Every bit pattern must decode, including unused encodings. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

namespace Symbols

structure Codec {v : ℕ} (X : Fin v → Type) (d : ℕ) where
  read : ∀ x, Pattern d → X x
  put : ∀ x, X x → Pattern d
  law : ∀ x u, read x (put x u) = u

structure Checks {v : ℕ} (X : Fin v → Type) (m w : ℕ) where
  name : Fin m → Fin w → Fin v
  accepts : ∀ i, ((j : Fin w) → X (name i j)) → Bool

variable {v w m d : ℕ} {X : Fin v → Type} {T : Checks X m w}
  {E : Codec X d} {i : Fin m} {a : ∀ x, X x} {b : Assignment (v*d)}

def block {n : ℕ} (d : ℕ) (b : Pattern (n*d)) (x : Fin n) : Pattern d :=
  fun j => b (finProdFinEquiv (x,j))

def encode (E : Codec X d) (a : ∀ x, X x) : Assignment (v*d) := fun i =>
  let p := finProdFinEquiv.symm i
  E.put p.1 (a p.1) p.2

def decode (E : Codec X d) (b : Assignment (v*d)) (x : Fin v) :=
  E.read x (block d b x)

@[simp] theorem roundtrip (E : Codec X d) (a : ∀ x, X x) :
    decode E (encode E a) = a := by
  funext x
  refine Eq.trans (congrArg (E.read x) ?_) (E.law x (a x))
  funext j
  change encode E a (finProdFinEquiv (x,j)) = _
  unfold encode
  rw [Equiv.symm_apply_apply]

def accepted (T : Checks X m w) (a : ∀ x, X x) (i : Fin m) :=
  T.accepts i (fun j => a (T.name i j))

def violations (T : Checks X m w) (a : ∀ x, X x) :=
  Finset.univ.filter (fun i => accepted T a i ≠ true)

def Solvable (T : Checks X m w) := ∃ a, ∀ i, accepted T a i = true

def flatten (E : Codec X d) (T : Checks X m w) : System (v*d) m (w*d) where
  name i j :=
    let p := finProdFinEquiv.symm j
    finProdFinEquiv (T.name i p.1,p.2)
  accepts i p := T.accepts i (fun j => E.read _ (block d p j))

theorem same_test (E : Codec X d) (T : Checks X m w) (b : Assignment (v*d)) (i : Fin m) :
    (flatten E T).accepts i (input (flatten E T) b i) = accepted T (decode E b) i := by
  unfold accepted decode flatten input block
  simp only [Equiv.symm_apply_apply]

theorem same_failures (E : Codec X d) (T : Checks X m w) (b : Assignment (v*d)) :
    failures (flatten E T) b = violations T (decode E b) := by
  simp [failures,same_test,violations]

theorem solvable (E : Codec X d) (T : Checks X m w) :
    Satisfiable (flatten E T) ↔ Solvable T := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨decode E b,fun i => ?_⟩
    rw [← same_test]
    exact h i
  rintro ⟨a,h⟩
  refine ⟨encode E a,fun i => ?_⟩
  rw [Pass,same_test,roundtrip]
  exact h i

end Symbols

end FccHP.Test
